//! Definitional equality on closures. Prefer congruence at a shared head.
//! Failure of a speculative rule is never a reason to accept a declaration.
use crate::env::*;
use crate::plan::HINT_SHIFT;
use crate::primitives::{CONST_DEF,CONST_CTOR,CONST_INDUCT};
use crate::term::{Eval,Term,EMPTY,LOCAL,SHIFT};
use crate::{Checked,ErrorKind};

impl Eval<'_> {
    #[inline]
    pub fn equal(&mut self,a:Term,b:Term,d:u16) -> Checked<bool> {
        self.equal_mode(a,b,d,true)
    }

    // The original judgment tries proof irrelevance once on its WHNFs.
    // A continuation after delta cannot re-enter that rule. Comparisons
    // of arguments, domains and bodies start new, independent judgments.
    #[inline(never)]
    fn equal_mode(&mut self,a:Term,b:Term,d:u16,proof:bool) -> Checked<bool> {
        #[cfg(feature="trace")] {self.stats[3]+=1;}
        if self.same_closure(a,b) {return Ok(true);}
        self.step(d)?;
        // Congruence on matching non-reducible static APP heads succeeds 99.95% of
        // the time; bypass canonical()+eq_memo when at least one side is single-ref.
        if ((a.bits() as u32) & 0xf800_0000)==((APP as u32)<<SHIFT)
            && ((b.bits() as u32) & 0xf800_0000)==((APP as u32)<<SHIFT)
        {
            let na=self.node(a);
            let nb=self.node(b);
            if na.c==nb.c && !(na.multi_ref() && nb.multi_ref()) && (na.c & (15<<SHIFT))==((CONST as u32)<<SHIFT) {
                let hc=self.close(na.c,a.ctx);
                let id=self.slot(hc);
                if self.env.modes[id as usize]==0 && (hc.dynamic() || a.ctx==b.ctx || self.same_const(hc,self.close(nb.c,b.ctx))?) {
                    if self.shared_args(a,b,false,d+1)? {return Ok(true);}
                }
            }
        }
        let a=self.canonical(a);
        let b=self.canonical(b);
        if a==b {return Ok(true);}
        match (a.kind(),b.kind()) {
            (SORT,SORT) => {
                let x=self.sort_level(a)?;
                let y=self.sort_level(b)?;
                return self.univ.equal(x,y);
            }
            (NAT,NAT) => return Ok(false),
            (BIG,BIG) => return Ok(self.number(a)?==self.number(b)?),
            (STR,STR) => return Ok(self.env.strings[self.node(a).a as usize]==self.env.strings[self.node(b).a as usize]),
            (STR,_) => {
                let a=self.expand_str(a)?;
                let a=self.whnf(a,true,d+1)?;
                return self.equal_mode(a,b,d+1,proof);
            }
            (_,STR) => {
                let b=self.expand_str(b)?;
                let b=self.whnf(b,true,d+1)?;
                return self.equal_mode(a,b,d+1,proof);
            }
            (CONST,CONST) if self.same_const(a,b)? => return Ok(true),
            _ => {}
        }
        // Identical handles have already returned. Equality caches canonical
        // unordered pairs with separate strict and proof-irrelevant result bits.
        if let Some(v)=self.eq_memo.get_mode(a,b,proof) {return Ok(v);}
        self.visited+=1;
        #[cfg(feature="trace")] let at=self.visited;
        let result=if self.pressure()<14500 {self.convert(a,b,d,proof)} else {
            let base=self.mark();
            let result=self.convert(a,b,d,proof);
            self.release(base)?;
            result
        };
        #[cfg(feature="trace")] if self.visited-at>10000 && std::env::var_os("LAMB_EQ").is_some() {
           eprintln!("EQ {} d={} work={} {result:?} {} vs {}",self.row,d,self.visited-at,self.desc(a,2),self.desc(b,2));
        }
        let result=result?;
        self.eq_memo.put_mode(a,b,proof,result);
        Ok(result)
    }

    #[inline(never)]
    fn convert(&mut self,a:Term,b:Term,d:u16,proof:bool) -> Checked<bool> {
        let (ka,kb)=(a.kind(),b.kind());
        if matches!((ka,kb),(PI,PI)|(LAM,LAM)) {
            let scope=self.bound;
            let eq=self.telescope(a,b,d);
            self.bound=scope;
            return eq;
        }

        // Resolve the two heads once. Recursors and primitives still
        // require core WHNF before congruence. Ordinary definitions and
        // neutral variables cannot reduce in this mode.
        let ha=self.head(a);
        let hb=self.head(b);
        let a_const=ha.kind()==CONST;
        let b_const=hb.kind()==CONST;
        let slot_a=if a_const {self.slot(ha)} else {0};
        let slot_b=if b_const {self.slot(hb)} else {0};
        let mode_a=if a_const {self.env.modes[slot_a as usize]} else {0};
        let mode_b=if b_const {self.env.modes[slot_b as usize]} else {0};
        let mut changed=false;
        if self.env.compat_lean4 && ka==PROJ && kb==PROJ {
            let (i,j,s)=self.projection(a);
            let (k,l,t)=self.projection(b);
            if i==k && j==l && self.equal(s,t,d+1)? {return Ok(true);}
        }
        let u=if matches!(ka,PROJ|LET)
            || (ka==LOCAL && self.local(a).val!=EMPTY)
            || (ka==APP && !((a_const && mode_a<2) || (ha.kind()==LOCAL && self.local(ha).val==EMPTY))) {
            let r=self.whnf_canon_reducible(a,false,d+1)?;
            if !self.same_closure(r,a) {changed=true;}
            r
        } else {a};
        let v=if matches!(kb,PROJ|LET)
            || (kb==LOCAL && self.local(b).val!=EMPTY)
            || (kb==APP && !((b_const && mode_b<2) || (hb.kind()==LOCAL && self.local(hb).val==EMPTY))) {
            let r=self.whnf_canon_reducible(b,false,d+1)?;
            if !changed && !self.same_closure(r,b) {changed=true;}
            r
        } else {b};
        if changed {return self.equal_mode(u,v,d+1,proof);}
        if ka==PROJ && kb==PROJ {
            let (i,j,s)=self.projection(a);
            let (k,l,t)=self.projection(b);
            if i==k && j==l && self.equal(s,t,d+1)? {return Ok(true);}
        }
        let pa=if a_const {self.priority_known(slot_a,mode_a)} else {0};
        let shared=ka==APP && kb==APP && (ha==hb || (a_const && b_const && slot_a==slot_b && self.same_const(ha,hb)?));
        if shared && self.shared_args(a,b,pa!=0,d+1)? {return Ok(true);}
        let pb=if b_const {self.priority_known(slot_b,mode_b)} else {0};
        if proof && !self.non_proof(ha) && !self.non_proof(hb) && self.proofs(ha,a,b,d+1)? {return Ok(true);}
        // Collapse `Nat.add x k` (with constant `k`) to affine offset `(x, k)` before
        // lazy delta unfolds `Nat.brecOn` `k` steps deep (e.g. `Nat.add x 57344`).
        let nat_add=self.env.builtins.nat_ops[0];
        if nat_add!=0 && ((a_const && slot_a==nat_add) || (b_const && slot_b==nat_add)) {
            if let Some(eq)=self.nat_offset_eq(a,b,d+1)? {return Ok(eq);}
        }
        // Reducibility affects the order only. Never unfold theorem or
        // opaque bodies, nor a definition outside this row's prefix.
        if pa!=0 || pb!=0 {
            let u=if pb==0 {self.whnf_canon_reducible(a,true,d+1)?} else if pa>=pb {self.delta(a)?} else {a};
            let v=if pa==0 {self.whnf_canon_reducible(b,true,d+1)?} else if pb>=pa {self.delta(b)?} else {b};
            if a==u && b==v {return Err(ErrorKind::WhnfLimit);}
            return self.equal_mode(u,v,d+1,false);
        }
        self.convert_fallback(a,b,ka,kb,ha,hb,shared,d)
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn convert_fallback(&mut self,a:Term,b:Term,ka:u8,kb:u8,ha:Term,hb:Term,shared:bool,d:u16) -> Checked<bool> {
        if ka==LAM {return self.eta(a,b,d+1);}
        if kb==LAM {return self.eta(b,a,d+1);}
        if (matches!(ka,NAT|BIG) || matches!(kb,NAT|BIG)) && self.env.builtins.nat!=0 {
            let x=self.nat_value(a,d+1)?;
            if x.is_some() && x==self.nat_value(b,d+1)? {return Ok(true);}
        }
        if ka==APP && kb==APP && !shared && self.congruent(a,b,true,d+1)? {return Ok(true);}
        if self.struct_eta(ha,a,b,d+1)? {return Ok(true);}
        if self.struct_eta(hb,b,a,d+1)? {return Ok(true);}
        self.unit_like(a,b,d+1)
    }

    // Once the outer pair of binders is known, compare the telescope
    // directly. Every matched pair still uses a common fresh local and
    // checks its domain in the context of all preceding binders.
    fn telescope(&mut self,mut a:Term,mut b:Term,mut d:u16) -> Checked<bool> {
        loop {
            #[cfg(feature="trace")] {self.stats[11+usize::from(a.kind()==LAM)]+=1;}
            let left=self.node(a);
            let right=self.node(b);
            let da=self.close(left.a,a.ctx);
            let db=self.close(right.a,b.ctx);
            if da!=db && !self.equal(da,db,d+1)? {return Ok(false);}
            let x=self.open_binder(da,left.b,right.b)?;
            a=self.codomain(a,x,d+1)?;
            b=self.codomain(b,x,d+1)?;
            d+=1;
            if !matches!((a.kind(),b.kind()),(LAM,LAM)|(PI,PI)) {
                return self.equal(a,b,d);
            }
            if self.same_closure(a,b) {return Ok(true);}
            self.step(d)?;
            self.visited+=1;
        }
    }

    #[inline]
    pub fn head(&self,mut t:Term) -> Term {
        while t.kind()==APP {
            t=if t.dynamic() {self.pair(t).0} else {self.close(self.node(t).c,t.ctx)};
        }
        t
    }

    #[inline(never)]
    fn non_proof(&self,head:Term) -> bool {
        match head.kind() {
            CONST => self.env.entry(self.slot(head)).non_prop(),
            SORT|PI|NAT|BIG|STR => true,
            LOCAL => {
                let ty=self.local(head).ty;
                if ty.kind()==SORT {return true;}
                let h=self.head(ty);
                if h.kind()!=CONST {return false;}
                let e=self.env.entry(self.slot(h));
                e.kind()==CONST_INDUCT && self.env.ind[e.value as usize].positive_sort
            }
            _ => false
        }
    }

    #[inline]
    fn priority(&self,h:Term) -> u64 {
        if h.kind()!=CONST {return 0;}
        let id=self.slot(h);
        self.priority_known(id,self.env.modes[id as usize])
    }

    #[inline]
    fn priority_known(&self,id:u32,mode:u8) -> u64 {
        if mode==0 {return 0;}
        let e=self.env.entry(id);
        if e.kind()!=CONST_DEF {return 0;}
        match (e.flags >> HINT_SHIFT)&3 {
            1 => u64::MAX,
            2 => 2+u64::from(e.height),
            _ => 1
        }
    }

    // Peel both spines together. A physically shared prefix already
    // establishes every comparison to its left. Keep the argument order
    // of the scalar judgment and use the spill path for longer chains.
    #[inline(never)]
    fn shared_args(&mut self,a:Term,b:Term,delta:bool,d:u16) -> Checked<bool> {
        let mut args=[(EMPTY,EMPTY);16];
        let (mut x,mut y)=(a,b);
        let mut n=0;
        while x.kind()==APP && y.kind()==APP && x!=y {
            let (f,g,same_fg)=if !x.dynamic() && !y.dynamic() {
                let nx=self.node(x);
                let ny=self.node(y);
                let same_ctx=x.ctx==y.ctx;
                if !(same_ctx && nx.b==ny.b) {
                    let i=self.close(nx.b,x.ctx);
                    let j=self.close(ny.b,y.ctx);
                    if i!=j {
                        if delta && (i.kind()==LAM && j.kind()==LAM && i.index()==j.index()
                            || i.kind()==LOCAL && j.kind()==LOCAL) && !self.same_closure(i,j) {
                            return Ok(false);
                        }
                        if n==args.len() {return self.congruent(a,b,false,d);}
                        args[n]=(i,j);
                        n+=1;
                    }
                }
                if same_ctx && nx.a==ny.a {
                    x=self.close(nx.a,x.ctx);
                    y=x;
                    break;
                }
                let f=self.close(nx.a,x.ctx);
                let g=self.close(ny.a,y.ctx);
                (f,g,f==g || self.same_closure(f,g))
            } else {
                let (f,i)=self.pair(x);
                let (g,j)=self.pair(y);
                if i!=j {
                    if delta && (i.kind()==LAM && j.kind()==LAM && i.index()==j.index()
                        || i.kind()==LOCAL && j.kind()==LOCAL) && !self.same_closure(i,j) {
                        return Ok(false);
                    }
                    if n==args.len() {return self.congruent(a,b,false,d);}
                    args[n]=(i,j);
                    n+=1;
                }
                (f,g,f==g || self.same_closure(f,g))
            };
            if same_fg {x=f;y=f;break;}
            x=f;
            y=g;
        }
        if x!=y && (x.kind()==APP || y.kind()==APP) {return Ok(false);}
        while n>0 {
            n-=1;
            let (i,j)=args[n];
            if !self.equal(i,j,d+1)? {return Ok(false);}
        }
        Ok(true)
    }

    #[inline(never)]
    fn congruent(&mut self,a:Term,b:Term,deep:bool,d:u16) -> Checked<bool> {
        let mut l=crate::reduce::Spine::new();
        let mut r=crate::reduce::Spine::new();
        self.spine_into(a,&mut l)?;
        self.spine_into(b,&mut r)?;
        if l.len()!=r.len() {return Ok(false);}
        if deep && !self.equal(l.head,r.head,d+1)? {return Ok(false);}
        // A reducible eliminator can discard every unselected minor.
        // Speculative congruence must not force the full branch tree.
        if !deep && self.priority(l.head)!=0 {
            for i in 0..l.len() {
                let a=l.arg(i);
                let b=r.arg(i);
                if !self.same_closure(a,b) && (a.kind()==LAM && b.kind()==LAM && a.index()==b.index() || a.kind()==LOCAL && b.kind()==LOCAL) {
                    return Ok(false);
                }
            }
        }
        for i in 0..l.len() {
            if !self.equal(l.arg(i),r.arg(i),d+1)? {return Ok(false);}
        }
        Ok(true)
    }

    #[inline(never)]
    fn proofs(&mut self,ha:Term,a:Term,b:Term,d:u16) -> Checked<bool> {
        #[cfg(feature="trace")] {self.stats[6]+=1;}
        let ty=self.known_type(a,d+1)?;
        let known_prop=ha.kind()==CONST && self.env.is_prop_result(self.slot(ha));
        if !known_prop {
            let l=self.sort_mode::<false>(ty,d+1)?;
            if !self.univ.zero(l)? {return Ok(false);}
        }
        #[cfg(feature="trace")] {self.stats[7]+=1;}
        // The scalar checker re-infers instantiated proof arguments.
        // Congruence under a proof-erasing family can identify two
        // types that disagree after iota on just one of their majors.
        // A non-K proposition with a computational eliminator can make
        // that distinction observable. Require a scalar replay there.
        if self.env.has_observed_proof {
            let norm=self.whnf(ty,true,d+1)?;
            let head=self.head(norm);
            if head.kind()==CONST {
                let id=self.slot(head);
                let e=self.env.entry(id);
                if e.kind()==CONST_INDUCT && self.env.ind[e.value as usize].observed_proof {
                    #[cfg(feature="trace")] eprintln!("DECLINE_PROOF {} {} {}",self.row,e.name,id);
                    return Err(ErrorKind::Other);
                }
            }
        }
        let other=self.known_type(b,d+1)?;
        self.equal(ty,other,d+1)
    }

    #[inline(never)]
    fn eta(&mut self,lam:Term,other:Term,d:u16) -> Checked<bool> {
        let ty=self.known_type(other,d+1)?;
        let pi=self.whnf(ty,true,d+1)?;
        if pi.kind()!=PI {return Ok(false);}
        let n=self.node(lam);
        let dom=self.close(n.a,lam.ctx);
        let other_dom=self.close(self.node(pi).a,pi.ctx);
        if !self.equal(dom,other_dom,d+1)? {return Ok(false);}
        let scope=self.bound;
        let x=self.fresh(dom,EMPTY)?;
        let body=self.enter(n.b,lam.ctx,x)?;
        let applied=self.app(other,x)?;
        let eq=self.equal(body,applied,d+1);
        self.bound=scope;
        eq
    }

    #[inline(never)]
    fn struct_eta(&mut self,h:Term,ctor:Term,other:Term,d:u16) -> Checked<bool> {
        if h.kind()!=CONST {return Ok(false);}
        let id=self.slot(h);
        let entry=self.env.entry(id);
        if entry.kind()!=CONST_CTOR {return Ok(false);}
        let c=self.env.ctor[entry.value as usize];
        let ind=self.env.entry(c.ind);
        if ind.kind()!=CONST_INDUCT {return Err(ErrorKind::InvalidInduct);}
        let meta=&self.env.ind[ind.value as usize];
        if meta.prop || meta.is_rec || meta.ctor!=id {return Ok(false);}
        let mut s=crate::reduce::Spine::new();
        self.spine_into(ctor,&mut s)?;
        if s.len()!=(c.params+c.fields) as usize {return Ok(false);}
        let a=self.known_type(ctor,d+1)?;
        let b=self.known_type(other,d+1)?;
        if !self.equal(a,b,d+1)? {return Ok(false);}
        for i in 0..c.fields {
            let x=self.project(c.ind,i,other)?;
            if !self.equal(s.arg((c.params+i) as usize),x,d+1)? {return Ok(false);}
        }
        Ok(true)
    }

    // Lean 4 `is_def_eq_unit_like`: any two inhabitants of a non-Prop, non-rec,
    // single-type, 1-ctor, 0-field, 0-index inductive are defeq even when
    // neither side is syntactically the constructor.
    #[cold]
    #[inline(never)]
    fn unit_like(&mut self,a:Term,b:Term,d:u16) -> Checked<bool> {
        if !self.env.has_unit_like
            || matches!(a.kind(),SORT|PI|NAT|BIG|STR)
            || matches!(b.kind(),SORT|PI|NAT|BIG|STR)
        {
            return Ok(false);
        }
        let ta=self.known_type(a,d+1)?;
        let tw=self.whnf(ta,true,d+1)?;
        let mut s=crate::reduce::Spine::new();
        self.spine_into(tw,&mut s)?;
        if s.head.kind()!=CONST {return Ok(false);}
        let id=self.slot(s.head);
        let entry=self.env.entry(id);
        if entry.kind()!=CONST_INDUCT {return Ok(false);}
        let meta=&self.env.ind[entry.value as usize];
        if meta.prop || meta.is_rec || meta.ctor==0 || meta.fields!=0 || s.len()!=meta.params as usize {
            return Ok(false);
        }
        let ctx=self.instance(s.head)?;
        let level=self.level(meta.sort_level,ctx)?;
        if self.univ.normalized_zero(level)? {return Ok(false);}
        let tb=self.known_type(b,d+1)?;
        self.equal(tw,tb,d+1)
    }

    // By induction on `k`, `Nat.add x k === Nat.succ^k x` for the Prelude-validated
    // `Nat.add`. Peeling constant offsets before unfolding `Nat.brecOn` keeps
    // comparisons like `Nat.add x 57344 === Nat.add (x + 57344) 57344` O(1).
    #[cold]
    #[inline(never)]
    fn nat_offset_eq(&mut self,a:Term,b:Term,d:u16) -> Checked<Option<bool>> {
        let bt=&self.env.builtins;
        if bt.nat==0 || bt.zero==0 || bt.succ==0 || bt.nat_ops[0]==0
            || !self.visible(bt.nat) || !self.visible(bt.zero) || !self.visible(bt.succ) || !self.visible(bt.nat_ops[0])
            || self.env.entry(bt.nat).kind()!=CONST_INDUCT
        {
            return Ok(None);
        }
        let Some((ba,oa))=self.nat_offset(a,d)? else {return Ok(None);};
        let Some((bb,ob))=self.nat_offset(b,d)? else {return Ok(None);};
        let same_base=match (ba,bb) {
            (None,None) => true,
            (Some(x),Some(y)) => self.same_closure(x,y),
            _ => false,
        };
        if same_base {
            if oa==ob {return Ok(Some(true));}
            if ba.is_none() || ba.is_some_and(|x| self.nat_neutral(x)) {
                return Ok(Some(false));
            }
            return Ok(None);
        }
        if oa==ob {
            let x=ba.unwrap_or_else(||Term::constant(bt.zero));
            let y=bb.unwrap_or_else(||Term::constant(bt.zero));
            if self.same_closure(x,a) && self.same_closure(y,b) {return Ok(None);}
            return self.equal(x,y,d+1).map(Some);
        }
        if oa>ob {
            if bb.is_none() || bb.is_some_and(|y| self.nat_neutral(y)) {
                return Ok(Some(false));
            }
        } else if ba.is_none() || ba.is_some_and(|x| self.nat_neutral(x)) {
            return Ok(Some(false));
        }
        Ok(None)
    }

    fn nat_neutral(&self,t:Term) -> bool {
        match t.kind() {
            LOCAL => self.local(t).val==EMPTY,
            CONST => {
                let id=self.slot(t);
                let k=self.env.entry(id).kind();
                k!=CONST_DEF && self.env.modes[id as usize]==0
            }
            _ => false,
        }
    }

    fn nat_offset(&mut self,mut t:Term,d:u16) -> Checked<Option<(Option<Term>,u128)>> {
        let prev=self.no_nat_add_unfold;
        self.no_nat_add_unfold=true;
        let res=(|| -> Checked<Option<(Option<Term>,u128)>> {
            let bt=&self.env.builtins;
            let add_id=bt.nat_ops[0];
            let succ_id=bt.succ;
            let zero_id=bt.zero;
            let mut off=0u128;
            for _ in 0..4096 {
                match t.kind() {
                    NAT | BIG => {
                        let v=self.number(t)?;
                        let Some(total)=off.checked_add(v) else {return Ok(None);};
                        return Ok(Some((None,total)));
                    }
                    CONST if self.slot(t)==zero_id => return Ok(Some((None,off))),
                    LOCAL if self.local(t).val==EMPTY => return Ok(Some((Some(t),off))),
                    APP => {
                        let (f,arg)=self.pair(t);
                        if f.kind()==CONST && self.slot(f)==succ_id {
                            let Some(next)=off.checked_add(1) else {return Ok(None);};
                            off=next;
                            t=arg;
                            continue;
                        }
                        if f.kind()==APP {
                            let (g,lhs)=self.pair(f);
                            if g.kind()==CONST && self.slot(g)==add_id {
                                if let Some(rv)=self.nat_lit_only(arg,d+1)? {
                                    let Some(next)=off.checked_add(rv) else {return Ok(None);};
                                    off=next;
                                    t=lhs;
                                    continue;
                                }
                                return Ok(Some((Some(t),off)));
                            }
                        }
                        let w=self.whnf(t,true,d+1)?;
                        if self.same_closure(w,t) {return Ok(Some((Some(t),off)));}
                        t=w;
                    }
                    _ => {
                        let w=self.whnf(t,true,d+1)?;
                        if self.same_closure(w,t) {return Ok(Some((Some(t),off)));}
                        t=w;
                    }
                }
            }
            Ok(None)
        })();
        self.no_nat_add_unfold=prev;
        res
    }
}
