//! Name resolution and declaration dependencies. Each named object has one
//! dense slot, including the implicit recursors and the four Quot constants.
//! A checked module is ordered by its original rows, never by completion time.
use crate::ir::{DeclRef, DeclSafety, ExprRef, NameRef};
use crate::{Checked, ErrorKind, Input};
use crate::primitives::{CONST_AXIOM, CONST_CTOR, CONST_DEF, CONST_INDUCT, CONST_OPAQUE, CONST_QUOT, CONST_REC, CONST_THM, SENTINEL};

pub(crate) const NON_SAFE: u32 = 1 << 4;
pub(crate) const NON_PROP: u32 = 1 << 5;
pub(crate) const HINT_SHIFT: u32 = 6;
pub(crate) const ARITY_SHIFT: u32 = 8;

#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct Entry {
    pub row: u32,
    pub name: u32,
    pub flags: u32,
    pub params: u32,
    pub ty: u32,
    pub value: u32,
    pub height: u32,
    pub cases:u32,
}

impl Entry {
    #[inline]
    pub fn kind(self) -> u32 { self.flags & 15 }
    #[inline]
    pub fn arity(self) -> u32 { self.flags >> ARITY_SHIFT }
    #[inline]
    pub fn is_safe(self) -> bool { self.flags & NON_SAFE == 0 }
    #[inline]
    pub fn non_prop(self) -> bool { self.flags & NON_PROP != 0 }
}

pub(crate) struct Plan {
    pub entries: Vec<Entry>,
    pub by_name: Vec<u32>,
    pub scalar: Vec<bool>,
    pub rows: Vec<u32>,
    pub expr_count: u32,
    pub nat: u32,
    pub string: u32,
    pub string_of_list: u32,
    pub axioms: Vec<u32>,
    pub recursors: Vec<(u32, u32)>,
    pub auxiliary: Vec<(u32, u32)>,
    pub quot: [u32; 4],
}

impl Plan {
    pub fn bind(&mut self, row: u32, name: u32, flags: u32, params: (u32, u32), ty: u32, value: u32) -> Checked<u32> {
        if self.entries.len()>=crate::env::MAX_NODES {return Err(ErrorKind::ArenaOom);}
        let id = self.entries.len() as u32;
        if name != SENTINEL {
            let slot = &mut self.by_name[name as usize];
            if *slot != 0 { return Err(ErrorKind::AlreadyDeclared); }
            *slot = id;
        }
        let (start, len) = params;
        if len >= (1 << (32 - ARITY_SHIFT)) { return Err(ErrorKind::LevelParamArity); }
        self.entries.push(Entry { row, name, flags: flags | (len << ARITY_SHIFT), params: start, ty, value, height: 0, cases:0 });
        Ok(id)
    }

    pub(crate) fn build_with_options(view: &Input<'_>, compat_lean4: bool) -> Checked<Self> {
        let mut plan = Self {
            entries: Vec::with_capacity((view.n_decls()+view.n_ind_types()+view.n_ind_ctors()+5) as usize),
            by_name: vec![0; view.n_names() as usize],
            scalar: vec![false; view.n_decls() as usize],
            rows: Vec::new(), expr_count: 0, nat: 0, string: 0, string_of_list: 0,
            recursors: Vec::new(), auxiliary: Vec::new(), quot: [0; 4], axioms: Vec::new(),
        };
        // Slot zero is permanently unbound. Distinct raw indices must also
        // denote distinct kernel names, verified against InternPool in lower().
        plan.entries.push(Entry {row:SENTINEL, flags:NON_SAFE, ..Entry::default()});
        // Name index 0 is Anon and never names a recursor; zero-init lets the OS supply zero pages.
        let mut rec = vec![0u32; view.n_names() as usize];
        let mut quot_names = [SENTINEL; 4];
        let mut nat = SENTINEL;
        let mut string = SENTINEL;
        let mut string_of_list = SENTINEL;
        let mut eq = SENTINEL;
        let (mut char_ty,mut list,mut bool_ty)=(SENTINEL,SENTINEL,SENTINEL);
        let mut implicit=Vec::new();
        for i in 1..view.n_names() {
            if let Some(NameRef::Str { parent, seg }) = view.name(i) {
                if parent == 0 {
                    match seg {
                        "Eq" => eq = i, "Nat" => nat = i, "String" => string = i,
                        "Char" => char_ty=i, "List" => list=i, "Bool" => bool_ty=i,
                        "Quot" => quot_names[0] = i, _ => {}
                    }
                }
                if (parent==char_ty && seg=="ofNat") || (parent==list && matches!(seg,"nil"|"cons"))
                    || (parent==string && matches!(seg,"mk"|"ofList")) || (parent==bool_ty && matches!(seg,"true"|"false"))
                    || (parent==nat && matches!(seg,"zero"|"succ")) {
                    implicit.push(i);
                    if parent == string && seg == "ofList" { string_of_list = i; }
                }
                if parent == quot_names[0] {
                    match seg {
                        "mk" => quot_names[1] = i, "lift" => quot_names[2] = i,
                        "ind" => quot_names[3] = i, _ => {}
                    }
                }
                if seg == "rec" { rec[parent as usize] = i; }
                if seg.starts_with("rec_") {plan.auxiliary.push((i,parent));}
            }
        }
        let mut quotient = false;
        for i in 0..view.n_decls() {
            let non_safe = |yes:bool| if yes { NON_SAFE } else { 0 };
            let special = match view.decl(i).ok_or(ErrorKind::MalformedIr)? {
                DeclRef::Axiom{name,ty,lparams_start,lparams_len,is_unsafe} => {
                    plan.bind(i,name,CONST_AXIOM | non_safe(is_unsafe),(lparams_start,lparams_len),ty,SENTINEL)?;
                    plan.axioms.push(name);
                    is_unsafe
                }
                DeclRef::Def{name,ty,val,lparams_start,lparams_len,safety,hints} => {
                    let other = safety != DeclSafety::Safe;
                    let flags = CONST_DEF | non_safe(other) | (hints.kind_u32() << HINT_SHIFT);
                    let slot = plan.bind(i,name,flags,(lparams_start,lparams_len),ty,val)?;
                    plan.entries[slot as usize].height = hints.height_u32();
                    other
                }
                DeclRef::Thm{name,ty,val,lparams_start,lparams_len} => {
                    plan.bind(i,name,CONST_THM,(lparams_start,lparams_len),ty,val)?;
                    false
                }
                DeclRef::Opaque{name,ty,val,lparams_start,lparams_len,is_unsafe} => {
                    plan.bind(i,name,CONST_OPAQUE | non_safe(is_unsafe),(lparams_start,lparams_len),ty,val)?;
                    is_unsafe
                }
                DeclRef::Induct{ind_type_start, ind_type_len, lparams_start, lparams_len, is_unsafe,..} => {
                    let lp = (lparams_start,lparams_len);
                    let safety = non_safe(is_unsafe);
                    for j in ind_type_start..ind_type_start+ind_type_len {
                        let ind = view.ind_type(j).ok_or(ErrorKind::MalformedIr)?;
                        let id = plan.bind(i,ind.name,CONST_INDUCT | safety,lp,ind.ty,SENTINEL)?;
                        let rname = rec[ind.name as usize];
                        let rid = plan.bind(i,if rname == 0 { SENTINEL } else { rname },CONST_REC | safety,(0,0),SENTINEL,SENTINEL)?;
                        plan.recursors.push((id,rid));
                        for k in ind.ctor_start..ind.ctor_start+ind.ctor_len {
                            let ctor = view.ind_ctor(k).ok_or(ErrorKind::MalformedIr)?;
                            plan.bind(i,ctor.name,CONST_CTOR | safety,lp,ctor.ty,SENTINEL)?;
                        }
                    }
                    true
                }
                DeclRef::Quot => {
                    if !quotient {
                        for (kind, &name) in quot_names.iter().enumerate() {
                            plan.quot[kind] = plan.bind(i,name,CONST_QUOT,(0,0),SENTINEL,kind as u32)?;
                        }
                    }
                    quotient = true;
                    true
                }
                DeclRef::MutualDef {mut_def_start,mut_def_len} => {
                    for j in mut_def_start..mut_def_start+mut_def_len {
                        let m = view.mut_def(j).ok_or(ErrorKind::MalformedIr)?;
                        let slot = plan.bind(i,m.name,CONST_DEF | NON_SAFE | (m.hints.kind_u32()<<HINT_SHIFT),
                                           (m.lparams_start,m.lparams_len),m.ty,m.val)?;
                        plan.entries[slot as usize].height = m.hints.height_u32();
                    }
                    true
                }
            };
            plan.scalar[i as usize] = special;
        }
        let slot = |name:u32| plan.by_name.get(name as usize).copied().unwrap_or_default();
        plan.nat = slot(nat);
        plan.string = slot(string);
        plan.string_of_list = slot(string_of_list);
        if quotient {
            let id = slot(eq);
            if id == 0 {return Err(ErrorKind::InvalidQuot);}
            plan.scalar[plan.entries[id as usize].row as usize] = true;
        }
        if !compat_lean4 {
            plan.select_eliminators(view, compat_lean4);
        }
        implicit.extend([nat,string,char_ty,bool_ty,list]);
        plan.close(view,&implicit)?;
        Ok(plan)
    }

    // Projection-based eliminators for structures in Prop can compare
    // the original proof with the constructor rebuilt from its fields.
    // Validate these wrappers alongside the scalar inductives. This is
    // only scheduling. The evaluator separately declines conversions
    // that observe such proofs, however they arise.
    //
    // `--compat lean4` hook point: once Track A/C land the Lean 4
    // proof-irrelevance / subsingleton-elim toggle, thread `compat_lean4`
    // here (and into `convert.rs::proofs()` at the `observed_proof` check).
    fn select_eliminators(&mut self, view:&Input<'_>, _compat_lean4: bool) {
        if self.recursors.is_empty() {
            return;
        }
        let mut prop=vec![false;self.entries.len()];
        for &(ind,_) in &self.recursors {
            let mut ty=self.entries[ind as usize].ty;
            for _ in 0..64 {
                match view.expr(ty) {
                    Some(ExprRef::Forall{body,..})=>ty=body,
                    Some(ExprRef::Sort(l))=>{
                        prop[ind as usize]=matches!(view.level(l),Some(crate::ir::LevelRef::Zero));
                        break;
                    }
                    _=>break,
                }
            }
        }
        let uses_projection=|arg| matches!(view.expr(arg),
            Some(ExprRef::Proj{type_name,..}) if prop[self.by_name[type_name as usize] as usize]);
        for e in &self.entries {
            if e.kind()!=CONST_DEF || self.scalar[e.row as usize] {continue;}
            let mut v=e.value;
            let mut projects=false;
            for _ in 0..64 {
                match view.expr(v) {
                    Some(ExprRef::Lam{body,..})=>v=body,
                    Some(ExprRef::App{fn_expr,arg_expr}) if uses_projection(arg_expr)=>{
                        projects=true;
                        v=fn_expr;
                    }
                    Some(ExprRef::BVar(_)) if projects=>{
                        self.scalar[e.row as usize]=true;
                        break;
                    }
                    _=>break,
                }
            }
        }
    }

    // Reverse propagation on the topological order. A single visited bit per
    // expression suffices across all selected roots. Missing implicit names
    // or non-backward dependencies cannot provide acceptance on this path.
    fn close(&mut self, view: &Input<'_>, implicit:&[u32]) -> Checked<()> {
        let mut needed = self.scalar.clone();
        // The scalar VM can construct these constants without a Const
        // node in the input, including Char.ofNat for an empty string.
        // Include every present helper before closing the dependencies.
        // Selection retains the original order, so a delayed reduction
        // can see a helper declared between the literal and its use.
        for &name in implicit {
            if let Some(&id)=self.by_name.get(name as usize) {
                if id!=0 {needed[self.entries[id as usize].row as usize]=true;}
            }
        }
        let mut seen = vec![0u64; (view.n_exprs() as usize).div_ceil(64)];
        let mut stack = Vec::with_capacity(64);
        for id in (1..self.entries.len()).rev() {
            let entry = self.entries[id];
            if !needed[entry.row as usize] { continue; }
            if entry.ty != SENTINEL { stack.push(entry.ty); }
            if (entry.kind()==CONST_DEF || self.scalar[entry.row as usize] && entry.kind()<=CONST_OPAQUE) && entry.value != SENTINEL { stack.push(entry.value); }
            while let Some(idx) = stack.pop() {
                let w = (idx as usize) >> 6;
                let bit = 1u64 << (idx & 63);
                if seen[w] & bit != 0 { continue; }
                seen[w] |= bit;
                self.expr_count += 1;
                let dep = match view.expr(idx).ok_or(ErrorKind::MalformedIr)? {
                    ExprRef::BVar(_) | ExprRef::Sort(_) => continue,
                    ExprRef::Const{name,..} => self.by_name[name as usize],
                    ExprRef::LitNat(_) => self.nat,
                    ExprRef::LitStr(_) => self.string,
                    ExprRef::App{fn_expr,arg_expr} => {stack.extend([fn_expr,arg_expr]); continue;}
                    ExprRef::Lam{ty,body,..} | ExprRef::Forall{ty,body,..} => {stack.extend([ty,body]);continue;}
                    ExprRef::Let{ty,val,body,..} => {stack.extend([ty,val,body]);continue;}
                    ExprRef::Proj{type_name,struct_expr,..} => {stack.push(struct_expr); self.by_name[type_name as usize]}
                };
                // A nested recursor is generated only after the scalar
                // positivity pass. Its owner is an already-selected induction.
                // Do not bind the reference until that pass generates it.
                if dep == 0 {
                    if let Some(ExprRef::Const{name,..})=view.expr(idx) {
                        if self.auxiliary.iter().any(|&(n,_)|n==name) {continue;}
                    }
                    return Err(ErrorKind::UnknownConstant);
                }
                let row = self.entries[dep as usize].row;
                if row > entry.row {return Err(ErrorKind::UnknownConstant);}
                needed[row as usize] = true;
            }
        }
        self.rows = needed.iter().enumerate().filter_map(|(i,&selected)| selected.then_some(i as u32)).collect();
        Ok(())
    }
}
