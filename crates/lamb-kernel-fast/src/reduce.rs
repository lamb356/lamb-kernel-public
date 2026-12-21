//! Demand-driven weak-head reduction. Beta reduction binds the existing
//! argument closure. Only applications introduced by a reduction need local
//! storage. The common small application spine stays on the native stack.
use crate::env::*;
use crate::plan::Entry;
use crate::primitives::{CONST_CTOR,CONST_DEF,CONST_INDUCT,CONST_REC,CONST_THM,SENTINEL};
use crate::term::{Eval,Term,EMPTY,LOCAL,MASK,OPEN,SHIFT,ULEV};
use crate::{Checked,ErrorKind};

const INLINE:usize = 16;

pub(crate) struct Spine {
    pub head:Term,
    inline:[Term;INLINE],
    spill:Vec<Term>,
    len:usize,
}

impl Spine {
    #[inline]
    pub fn new() -> Self {
        Self {head:EMPTY,inline:[EMPTY;INLINE],spill:Vec::new(),len:0}
    }
    #[inline]
    fn clear(&mut self) {
        self.len=0;
        self.spill.clear();
    }
    #[inline]
    fn push(&mut self,t:Term) -> Checked<()> {
        if self.len<INLINE {
            self.inline[self.len]=t;
            self.len+=1;
            Ok(())
        } else {
            self.push_spill(t)
        }
    }
    #[cold]
    #[inline(never)]
    fn push_spill(&mut self,t:Term) -> Checked<()> {
        if self.len<4096 {self.spill.push(t);self.len+=1;Ok(())}
        else {Err(ErrorKind::StackOverflow)}
    }
    #[inline]
    pub fn len(&self) -> usize {self.len}
    #[inline]
    pub fn arg(&self,i:usize) -> Term {
        let j=self.len-1-i;
        if j<INLINE {self.inline[j]} else {self.spill[j-INLINE]}
    }
}

impl Eval<'_> {
    #[inline]
    pub fn spine_into(&self,mut t:Term,spine:&mut Spine) -> Checked<()> {
        spine.clear();
        while t.kind()==APP {
            if t.dynamic() {
                let (f,x)=self.pair(t);
                spine.push(x)?;
                t=f;
            } else {
                let mut ctx=t.ctx;
                let mut id=t.index();
                loop {
                    let n=self.env.node(id);
                    spine.push(self.close(n.b,ctx))?;
                    let a=n.a;
                    if (a>>SHIFT)==APP as u32 {
                        if a&OPEN==0 {
                            ctx=if a&ULEV!=0 {self.levels_of(ctx)} else {0};
                        }
                        id=a&MASK;
                    } else {
                        t=self.close(a,ctx);
                        break;
                    }
                }
            }
        }
        spine.head=t;
        Ok(())
    }
    #[cfg(test)]
    #[inline]
    pub fn spine(&self,t:Term) -> Checked<Spine> {
        let mut spine=Spine::new();
        self.spine_into(t,&mut spine)?;
        Ok(spine)
    }

    #[inline]
    fn apply(&mut self,f:Term,x:Term) -> Checked<Term> {
        #[cfg(feature="trace")] {self.stats[5]+=1;}
        if f.kind()==LAM {self.charge(self.node(f).b);self.enter(self.node(f).b,f.ctx,x)} else {self.app(f,x)}
    }

    fn apply_slice(&mut self,mut f:Term,s:&Spine,from:usize,end:usize) -> Checked<Term> {
        let mut i=from;
        if i+1<end && f.kind()==LAM {
            let (g,k)=self.beta_block(f,end-i,|j|s.arg(i+j))?;
            f=g;
            i+=k;
            #[cfg(feature="trace")] {self.stats[5]+=k as u64;}
        }
        while i<end {f=self.apply(f,s.arg(i))?;i+=1;}
        Ok(f)
    }

    #[inline]
    fn unfold(&mut self,c:Term) -> Checked<Term> {
        let entry=self.env.entry(self.slot(c));
        self.unfold_entry(c,entry)
    }

    #[inline]
    fn unfold_entry(&mut self,c:Term,entry:Entry) -> Checked<Term> {
        #[cfg(feature="trace")] {self.stats[8]+=1;}
        let ctx=self.instance(c)?;
        #[cfg(feature="trace")] if let Some(v)=&mut self.hist {v[entry.value as usize & (MAX_NODES-1)][1]+=1;}
        if entry.kind()!=CONST_DEF || !entry.is_safe() || entry.row>=self.row {
            return Err(ErrorKind::UnknownConstant);
        }
        Ok(self.close(entry.value,ctx))
    }

    pub fn delta(&mut self,t:Term) -> Checked<Term> {
        if t.kind()==CONST {return self.unfold(t);}
        let mut s=Spine::new();
        self.spine_into(t,&mut s)?;
        let body=self.unfold(s.head)?;
        self.apply_slice(body,&s,0,s.len)
    }

    #[inline]
    pub fn whnf(&mut self,t:Term,delta:bool,d:u16) -> Checked<Term> {
        self.whnf_inner(t,delta,d,false)
    }

    #[inline]
    #[allow(dead_code)]
    pub(crate) fn whnf_canon(&mut self,t:Term,delta:bool,d:u16) -> Checked<Term> {
        self.whnf_inner(t,delta,d,true)
    }

    #[inline]
    pub(crate) fn whnf_canon_reducible(&mut self,t:Term,delta:bool,d:u16) -> Checked<Term> {
        self.step(d)?;
        self.reduce_memo(t,delta,d)
    }

    #[inline]
    fn whnf_inner(&mut self,t:Term,delta:bool,d:u16,canon:bool) -> Checked<Term> {
        match t.kind() {
            LOCAL if self.local(t).val==EMPTY => return Ok(t),
            CONST if !delta || {
                let id=self.slot(t);
                let m=self.env.modes[id as usize];
                m==0 || (m==2 && self.env.entry(id).kind()!=CONST_DEF)
            } => return Ok(t),
            APP => {
                let h=self.head(t);
                if h.kind()==CONST && self.env.modes[self.slot(h) as usize]<=u8::from(!delta)
                    || h.kind()==LOCAL && self.local(h).val==EMPTY {return Ok(t);}
            }
            LOCAL|CONST|LET|PROJ => {}
            _ => return Ok(t)
        }
        self.step(d)?;
        let t=if canon {t} else {self.canonical(t)};
        self.reduce_memo(t,delta,d)
    }

    #[inline(never)]
    fn reduce_memo(&mut self,mut t:Term,delta:bool,d:u16) -> Checked<Term> {
        let no_nat=self.no_nat_add_unfold;
        if let Some(r)=self.whnf_memo.get_ex(t,delta,no_nat) {return Ok(r);}
        let orig=t;
        let (envs,apps)=self.watermark();
        let mut trail=[EMPTY;4];
        let mut saved=0;
        let result='red: {
            for round in 0..crate::vm::MAX_WHNF_STEPS {
                if round!=0 {
                    let k=t.kind();
                    let check=match k {
                        PROJ|LET => true,
                        APP => if t.dynamic() {t.ctx<apps} else {self.node(t).multi_ref()},
                        _ => false,
                    };
                    if check {
                        let x=self.canonical(t);
                        if let Some(r)=self.whnf_memo.get_ex(x,delta,no_nat) {break 'red Ok(r);}
                        if saved<trail.len() && (if x.dynamic() {x.kind()==APP && x.ctx<apps} else {x.ctx<envs}) {
                            trail[saved]=x;
                            saved+=1;
                        }
                    }
                }
                self.step(d)?;
                self.visited+=1;
                match t.kind() {
                    LOCAL => {
                        let val=self.local(t).val;
                        if val==EMPTY {break 'red Ok(t);}
                        t=val;
                    }
                    LET => {
                        let n=self.node(t);
                        self.charge(n.c);
                        t=self.enter(n.c,t.ctx,self.close(n.b,t.ctx))?;
                    }
                    CONST if delta && self.env.modes[self.slot(t) as usize]!=0 => {
                        let entry=self.env.entry(self.slot(t));
                        if entry.kind()!=CONST_DEF {break 'red Ok(t);}
                        t=self.unfold_entry(t,entry)?;
                    }
                    APP => {
                        let (f,x)=self.pair(t);
                        if f.kind()==LAM {
                            let body=self.node(f).b;
                            self.charge(body);
                            t=self.enter(body,f.ctx,x)?;
                            continue;
                        }
                        match self.reduce_app(t,delta,d)? {
                            Some(next) => t=next,
                            None => break 'red Ok(t),
                        }
                    }
                    PROJ => match self.reduce_proj(t,d)? {
                        Some(next) => t=next,
                        None => break 'red Ok(t),
                    },
                    _ => break 'red Ok(t),
                }
            }
            Err(ErrorKind::WhnfLimit)
        }?;
        if trail[0]!=EMPTY {
            for u in trail {if u!=EMPTY {self.whnf_memo.put_ex(u,delta,no_nat,result);}}
        }
        self.whnf_memo.put_ex(orig,delta,no_nat,result);
        Ok(result)
    }

    pub(crate) fn expand_str(&mut self,t:Term) -> Checked<Term> {
        let b=&self.env.builtins;
        if b.string==0 || b.char_ty==0 || b.char_of_nat==0 || b.list_nil==0 || b.list_cons==0 {
            return Err(ErrorKind::Other);
        }
        let str_fn=if b.string_is_mk {b.string_mk} else {b.string_of_list};
        if str_fn==0 || self.env.entry(str_fn).arity()!=0
            || self.env.entry(b.char_ty).arity()!=0 || self.env.entry(b.char_of_nat).arity()!=0
            || self.env.entry(str_fn).row>self.row
            || self.env.entry(b.char_ty).row>self.row
            || self.env.entry(b.char_of_nat).row>self.row
            || self.env.entry(b.list_nil).row>self.row
            || self.env.entry(b.list_cons).row>self.row
        {
            return Err(ErrorKind::Other);
        }
        let nil_c=if self.env.entry(b.list_nil).arity()==0 {
            Term::constant(b.list_nil)
        } else if b.list_nil_0!=SENTINEL {
            Term::operand(u64::from(((CONST as u32)<<SHIFT)|b.list_nil_0))
        } else {
            return Err(ErrorKind::Other);
        };
        let cons_c=if self.env.entry(b.list_cons).arity()==0 {
            Term::constant(b.list_cons)
        } else if b.list_cons_0!=SENTINEL {
            Term::operand(u64::from(((CONST as u32)<<SHIFT)|b.list_cons_0))
        } else {
            return Err(ErrorKind::Other);
        };
        let char_c=Term::constant(b.char_ty);
        let char_of_nat=Term::constant(b.char_of_nat);
        let mut list=self.app(nil_c,char_c)?;
        let sidx=self.node(t).a as usize;
        let chars:Vec<u32>=self.env.strings[sidx].chars().rev().map(|c|c as u32).collect();
        for cp in chars {
            let ch=self.app(char_of_nat,Term::nat(cp))?;
            let step1=self.app(cons_c,char_c)?;
            let step2=self.app(step1,ch)?;
            list=self.app(step2,list)?;
        }
        self.app(Term::constant(str_fn),list)
    }

    #[inline(never)]
    fn reduce_proj(&mut self,t:Term,d:u16) -> Checked<Option<Term>> {
        let (ind,i,subject)=self.projection(t);
        let w=self.whnf(subject,true,d+1)?;
        let w=if w.kind()==STR {
            let e=self.expand_str(w)?;
            self.whnf(e,true,d+1)?
        } else {w};
        if w.kind()!=APP {return Ok(None);}
        let mut s=Spine::new();
        self.spine_into(w,&mut s)?;
        if s.head.kind()!=CONST {return Ok(None);}
        let ctor=self.env.entry(self.slot(s.head));
        if ctor.kind()!=CONST_CTOR {return Ok(None);}
        let info=self.env.ctor[ctor.value as usize];
        if info.ind!=ind || i>=info.fields || s.len!=(info.params+info.fields) as usize {return Ok(None);}
        Ok(Some(s.arg((info.params+i) as usize)))
    }

    #[inline(never)]
    fn reduce_app(&mut self,t:Term,delta:bool,d:u16) -> Checked<Option<Term>> {
        let mut s=Spine::new();
        self.spine_into(t,&mut s)?;
        let head=match s.head.kind() {
            CONST|LAM => s.head,
            LOCAL if self.local(s.head).val!=EMPTY => self.whnf(s.head,false,d+1)?,
            LET|PROJ => self.whnf(s.head,false,d+1)?,
            _ => return Ok(None),
        };
        if head.kind()==LAM || head!=s.head {
            return self.apply_slice(head,&s,0,s.len).map(Some);
        }
        if head.kind()==CONST {
            let id=self.slot(head);
            let mode=self.env.modes[id as usize];
            if mode==0 || (mode==1 && !delta) {return Ok(None);}
            let entry=self.env.entry(id);
            if mode==2 {
                if let Some(red)=self.special(id,entry,&s,d)? {return Ok(Some(red));}
                if self.no_nat_add_unfold && (id==self.env.builtins.nat_ops[0] || id==self.env.builtins.nat_ops[1]) && s.len==2 {
                    return Ok(None);
                }
            }
            if delta && entry.kind()==CONST_DEF {
                if entry.cases!=0 && entry.is_safe() && entry.row<self.row {
                    let plan=&self.env.cases[entry.cases as usize-1];
                    if let Some(v)=self.select_case(plan,&s,d)? {
                        return Ok(Some(v));
                    }
                }
                let f=self.unfold_entry(head,entry)?;
                return self.apply_slice(f,&s,0,s.len).map(Some);
            }
        }
        Ok(None)
    }

    #[inline(never)]
    fn special(&mut self,id:u32,entry:Entry,s:&Spine,d:u16) -> Checked<Option<Term>> {
        let b=&self.env.builtins;
        if entry.kind()==CONST_REC {
            return self.iota(&self.env.rec[entry.value as usize],s,d);
        }
        if id==b.quot[2] && s.len>=6 && self.visible(id) {
            return self.special_quot(s,d);
        }
        if s.len==1 && id==b.succ && entry.kind()==CONST_CTOR {
            return self.special_succ(s,d);
        }
        if s.len==2 && self.visible(b.nat) && self.env.entry(b.nat).kind()==CONST_INDUCT {
            if let Some(op)=b.nat_ops.iter().position(|&op|op==id) {
                return self.nat_op(op,s,d);
            }
        }
        Ok(None)
    }

    #[cold]
    #[inline(never)]
    fn special_quot(&mut self,s:&Spine,d:u16) -> Checked<Option<Term>> {
        let b=&self.env.builtins;
        let m=self.whnf(s.arg(5),true,d+1)?;
        if m.kind()==APP {
            let mut mk=Spine::new();
            self.spine_into(m,&mut mk)?;
            if mk.len==3 && mk.head.kind()==CONST && self.slot(mk.head)==b.quot[1] {
                let f=self.apply(s.arg(3),mk.arg(2))?;
                return self.apply_slice(f,s,6,s.len).map(Some);
            }
        }
        Ok(None)
    }

    #[cold]
    #[inline(never)]
    fn special_succ(&mut self,s:&Spine,_d:u16) -> Checked<Option<Term>> {
        // Do not eagerly force `arg0` via `whnf`: `Nat.succ e` is already in WHNF
        // unless `e` is already a numeral (forcing e.g. `Nat.add x 57344` recurses
        // 57,344 frames deep through `Nat.brecOn`). `nat_value` and `iota` reduce
        // `Nat.succ` arguments on demand without unbounded recursion.
        let a=s.arg(0);
        if matches!(a.kind(),NAT|BIG) {
            return self.integer(self.number(a)?.checked_add(1).ok_or(ErrorKind::Other)?).map(Some);
        }
        Ok(None)
    }

    #[inline(never)]
    fn select_case(&mut self,plan:&crate::cases::Cases,s:&Spine,d:u16) -> Checked<Option<Term>> {
        if s.len<plan.width as usize {return Ok(None);}
        let major=self.whnf(s.arg(plan.major as usize),true,d+1)?;
        if major.kind()==CONST {
            let id=self.slot(major);
            let e=self.env.entry(id);
            if e.kind()!=CONST_CTOR {return Ok(None);}
            let ctor=self.env.ctor[e.value as usize];
            if ctor.ind!=plan.ind || ctor.fields!=0 || ctor.params!=0 {return Ok(None);}
            let Some(branch)=plan.branches.iter().find(|b|b.ctor==id) else {return Ok(None);};
            self.step(d)?;
            self.charge(plan.body);
            self.charge(branch.body);
            if branch.tail!=SENTINEL {self.charge(branch.tail);}
            #[cfg(feature="trace")] {self.stats[4]+=1;}
            let minor=s.arg(branch.minor as usize);
            return self.apply_slice(minor,s,plan.width as usize,s.len).map(Some);
        }
        if major.kind()!=APP {return Ok(None);}
        let mut args=Spine::new();
        self.spine_into(major,&mut args)?;
        if args.head.kind()!=CONST {return Ok(None);}
        let id=self.slot(args.head);
        let e=self.env.entry(id);
        if e.kind()!=CONST_CTOR {return Ok(None);}
        let ctor=self.env.ctor[e.value as usize];
        if ctor.ind!=plan.ind || args.len!=(ctor.fields+ctor.params) as usize {return Ok(None);}
        let Some(branch)=plan.branches.iter().find(|b|b.ctor==id) else {return Ok(None);};
        // Account for the wrapper, the original rule and any forwarding
        // lambda. Reuse the caller's closures, including their levels.
        self.step(d)?;
        self.charge(plan.body);
        self.charge(branch.body);
        if branch.tail!=SENTINEL {self.charge(branch.tail);}
        #[cfg(feature="trace")] {self.stats[4]+=1;}
        let minor=s.arg(branch.minor as usize);
        let f=self.apply_slice(minor,&args,ctor.params as usize,args.len)?;
        self.apply_slice(f,s,plan.width as usize,s.len).map(Some)
    }

    #[inline(never)]
    fn iota(&mut self,r:&Recursor,s:&Spine,d:u16) -> Checked<Option<Term>> {
        #[cfg(feature="trace")] {self.stats[4]+=1;}
        let major=r.major as usize;
        if s.len<=major {return Ok(None);}
        #[cfg(feature="trace")]
        if self.stats[4]<65 && std::env::var_os("LAMB_DETAIL").is_some() {
            let h=self.spine(s.arg(major))?.head;
            eprintln!("IOTA {} {} {} {:?} {}",self.stats[4],d,self.env.entry(r.ind).name,h,if h.kind()==CONST {self.env.entry(self.slot(h)).name} else {0});
        }
        let m=self.whnf(s.arg(major),true,d+1)?;
        let m=if m.kind()==STR {
            let e=self.expand_str(m)?;
            self.whnf(e,true,d+1)?
        } else {m};
        let mut arg_buf=Spine::new();
        let args=if m.kind()==APP {self.spine_into(m,&mut arg_buf)?; Some(&arg_buf)} else {None};
        let (m_head,m_len)=match &args {
            Some(a) => (a.head,a.len),
            None => (m,0),
        };
        let ind=self.env.entry(r.ind);
        if ind.kind()!=CONST_INDUCT {return Ok(None);}
        let meta=&self.env.ind[ind.value as usize];
        #[cfg(feature="trace")] if !meta.positive_sort && r.k_type==SENTINEL && !r.rules.is_empty() {
            eprintln!("REC_PROP {} {} {}",self.row,ind.name,meta.prop);
        }
        let mut ctor=0;
        let mut fields=0;
        let mut m=m;
        let mut m_head=m_head;
        let mut m_len=m_len;
        let mut arg_buf_thm;
        let mut args=args;
        for _ in 0..32 {
            if m_head.kind()==CONST {
                let name=self.slot(m_head);
                let hd=self.env.entry(name);
                if hd.kind()==CONST_CTOR {
                    let info=self.env.ctor[hd.value as usize];
                    if m_len==(info.params+info.fields) as usize {
                        ctor=name;
                        fields=info.fields;
                    }
                    break;
                }
                if hd.kind()==CONST_THM && hd.value!=SENTINEL && hd.is_safe() && hd.row<self.row {
                    let Some(next)=self.unfold_thm_major(m_head,hd,args,d)? else {break;};
                    m=next;
                    if m.kind()==APP {
                        arg_buf_thm=Spine::new();
                        self.spine_into(m,&mut arg_buf_thm)?;
                        m_head=arg_buf_thm.head;
                        m_len=arg_buf_thm.len;
                        args=Some(&arg_buf_thm);
                    } else {
                        m_head=m;
                        m_len=0;
                        args=None;
                    }
                    continue;
                }
            }
            break;
        }
        if matches!(m.kind(),NAT|BIG) && r.ind==self.env.builtins.nat {
            let n=self.number(m)?;
            ctor=if n==0 {self.env.builtins.zero} else {self.env.builtins.succ};
            fields=u32::from(n!=0);
        }
        let ctx=self.instance(s.head)?;
        let mut eta=false;
        if ctor==0 && ((r.k_type!=SENTINEL && !r.rules.is_empty()) || (meta.ctor!=0 && !meta.prop && !meta.is_rec && !matches!(m.kind(),NAT|BIG|STR|LAM|PI|SORT))) {
            let (c,f,e)=self.iota_k_or_eta(r,meta,s,ctx,m,d)?;
            ctor=c; fields=f; eta=e;
        }
        let Some(rule)=r.rules.iter().find(|rule|rule.ctor==ctor && rule.fields==fields) else {
            return Ok(None);
        };
        if !eta && !matches!(m.kind(),NAT|BIG) && rule.body!=SENTINEL {
            let prefix=r.prefix as usize;
            let k=prefix+fields as usize;
            let f=match &args {
                Some(a) => {
                    let start=a.len-fields as usize;
                    self.bind_block(rule.body,ctx,k,|i| {
                        if i<prefix {s.arg(i)} else {a.arg(start+(i-prefix))}
                    })?
                }
                None => {
                    debug_assert_eq!(fields,0);
                    self.bind_block(rule.body,ctx,k,|i| s.arg(i))?
                }
            };
            #[cfg(feature="trace")] {self.stats[5]+=k as u64;}
            return self.apply_slice(f,s,major+1,s.len).map(Some);
        }
        let body=self.close(rule.rhs,ctx);
        let mut f=self.apply_slice(body,s,0,r.prefix as usize)?;
        for i in 0..fields {
            let x=if eta {self.project(r.ind,i,m)?}
                  else if matches!(m.kind(),NAT|BIG) {self.integer(self.number(m)?.checked_sub(1).ok_or(ErrorKind::Other)?)?}
                  else {args.as_ref().unwrap().arg(m_len-(fields-i) as usize)};
            f=self.apply(f,x)?;
        }
        self.apply_slice(f,s,major+1,s.len).map(Some)
    }

    // Lean 4's kernel unfolds TheoremInfo bodies when a recursor major premise
    // is blocked on a proof theorem (e.g. `abstractNestedProofs` lifting
    // `And.intro` out of `Rat.instEncodable` into `Rat.instEncodable._proof_1`).
    // Axioms, opaques, and general WHNF/defeq remain strictly non-unfolded.
    #[cold]
    #[inline(never)]
    fn unfold_thm_major(&mut self,head:Term,entry:Entry,args:Option<&Spine>,d:u16) -> Checked<Option<Term>> {
        let ctx=self.instance(head)?;
        let body=self.close(entry.value,ctx);
        let applied=match args {
            Some(a) => self.apply_slice(body,a,0,a.len)?,
            None => body,
        };
        let next=self.whnf(applied,true,d+1)?;
        let next=if next.kind()==STR {
            let e=self.expand_str(next)?;
            self.whnf(e,true,d+1)?
        } else {next};
        Ok(Some(next))
    }

    #[cold]
    #[inline(never)]
    fn iota_k_or_eta(&mut self,r:&Recursor,meta:&Inductive,s:&Spine,ctx:u32,m:Term,d:u16) -> Checked<(u32,u32,bool)> {
        if r.k_type!=SENTINEL && !r.rules.is_empty() {
            let exp=self.close(r.k_type,ctx);
            let expected=self.apply_slice(exp,s,0,meta.params as usize)?;
            let actual=self.known_type(m,d+1)?;
            if self.equal(expected,actual,d+1)? {return Ok((r.rules[0].ctor,0,false));}
        }
        if meta.ctor!=0 && !meta.prop && !meta.is_rec && !matches!(m.kind(),NAT|BIG|STR|LAM|PI|SORT) {
            let actual=self.known_type(m,d+1)?;
            let ty=self.whnf(actual,true,d+1)?;
            let (ty_head,ty_len)=if ty.kind()==APP {
                let mut sp=Spine::new();
                self.spine_into(ty,&mut sp)?;
                (sp.head,sp.len)
            } else {(ty,0)};
            if ty_head.kind()==CONST && self.slot(ty_head)==r.ind && ty_len==meta.params as usize {
                // A polymorphic structure may live in Prop at the major
                // premise's actual levels. Match the scalar eta guard on
                // that instantiation, even if the declaration is not Prop.
                let actual_ctx=self.instance(ty_head)?;
                let level=self.level(meta.sort_level,actual_ctx)?;
                if self.univ.normalized_zero(level)? {return Ok((0,0,false));}
                return Ok((meta.ctor,meta.fields,true));
            }
        }
        Ok((0,0,false))
    }

    pub fn nat_value(&mut self,mut t:Term,d:u16) -> Checked<Option<u128>> {
        let prev=self.no_nat_add_unfold;
        self.no_nat_add_unfold=true;
        let res=(|| -> Checked<Option<u128>> {
            let b=&self.env.builtins;
            let mut n=0u128;
            loop {
                self.step(d)?;
                t=self.whnf(t,true,d+1)?;
                match t.kind() {
                    NAT | BIG => return Ok(n.checked_add(self.number(t)?)),
                    CONST if self.slot(t)==b.zero && self.visible(b.zero) => return Ok(Some(n)),
                    APP => {
                        let (f,x)=self.pair(t);
                        if f.kind()!=CONST || self.slot(f)!=b.succ || !self.visible(b.succ) {return Ok(None);}
                        t=x;
                        n+=1;
                    }
                    _ => return Ok(None)
                }
            }
        })();
        self.no_nat_add_unfold=prev;
        res
    }

    // Extract a numeral without recursing through `whnf` on arbitrary `Nat.succ`
    // chains produced by unfolding `Nat.add` on a neutral left operand.
    pub(crate) fn nat_lit_only(&mut self,t:Term,d:u16) -> Checked<Option<u128>> {
        let prev=self.no_nat_add_unfold;
        self.no_nat_add_unfold=true;
        let res=(|| -> Checked<Option<u128>> {
            let b=&self.env.builtins;
            let mut cur=self.whnf(t,true,d+1)?;
            let mut n=0u128;
            loop {
                match cur.kind() {
                    NAT | BIG => return Ok(n.checked_add(self.number(cur)?)),
                    CONST if b.zero!=0 && self.slot(cur)==b.zero && self.visible(b.zero) => return Ok(Some(n)),
                    APP => {
                        let (f,x)=self.pair(cur);
                        if f.kind()!=CONST || b.succ==0 || self.slot(f)!=b.succ || !self.visible(b.succ) {
                            return Ok(None);
                        }
                        cur=x;
                        n=n.checked_add(1).ok_or(ErrorKind::Other)?;
                    }
                    _ => return Ok(None),
                }
            }
        })();
        self.no_nat_add_unfold=prev;
        res
    }

    #[inline(never)]
    fn nat_op(&mut self,op:usize,s:&Spine,d:u16) -> Checked<Option<Term>> {
        let Some(x)=self.nat_value(s.arg(0),d)? else {return Ok(None)};
        let Some(y)=self.nat_value(s.arg(1),d)? else {return Ok(None)};
        let v=match op {
            0 => x.checked_add(y),
            1 => Some(x.saturating_sub(y)),
            2 => x.checked_mul(y),
            3 if y==0 => Some(1),
            3 if x<2 => Some(x),
            3 => u32::try_from(y).ok().and_then(|e|x.checked_pow(e)),
            4 => Some(x.checked_div(y).unwrap_or(0)),
            5 => Some(x.checked_rem(y).unwrap_or(x)),
            6|7 => {
                let yes=if op==6 {x==y} else {x<=y};
                let b=&self.env.builtins;
                let id=if yes {b.bool_true} else {b.bool_false};
                if !self.visible(id) {return Err(ErrorKind::UnknownConstant);}
                return Ok(Some(Term::constant(id)));
            }
            _ => None
        };
        self.integer(v.ok_or(ErrorKind::Other)?).map(Some)
    }
}

#[cfg(test)]
mod tests {
    use crate::env::{Node,SharedEnv,APP,CONST,VAR};
    use crate::term::{Eval,Term};

    #[test]
    fn substituted_application_keeps_its_own_scope() {
        // Open (f #0) with a, then open (#0 b) with that closure.
        // The inner #0 still denotes a when flattening the outer spine.
        let mut env=SharedEnv::default();
        env.entries.push(Default::default());
        let var=env.append(Node::new(VAR,0,0,0)).unwrap();
        let f=env.append(Node::new(CONST,1,0,0)).unwrap();
        let b=env.append(Node::new(CONST,2,0,0)).unwrap();
        let inner=env.append(Node::new(APP,f,var,0)).unwrap();
        let outer=env.append(Node::new(APP,var,b,0)).unwrap();
        env.append(Node::new(APP,inner,outer,0)).unwrap();
        env.live_variables();
        env.templates();
        env.mark_non_prop();
        env.encode();
        let root=&env.nodes.last().unwrap().node;
        let mut buf=vec![0;crate::term::UNIVERSE_WORDS];
        let mut eval=Eval::new(&env,&mut buf).unwrap();
        eval.start(1,true).unwrap();
        let value=Term::constant(3);
        let g=eval.enter(root.a,0,value).unwrap();
        let t=eval.enter(root.b,0,g).unwrap();
        let s=eval.spine(t).unwrap();
        assert_eq!(s.head,Term::constant(1));
        assert_eq!(s.len(),2);
        assert_eq!(s.arg(0),value);
        assert_eq!(s.arg(1),Term::constant(2));
    }
}
