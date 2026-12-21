//! Bidirectional checking. In the common case a lambda is checked against a
//! Pi and its body is opened once. When inference really needs to synthesize
//! a Pi, its codomain is the type of the checked body under a substitution.
use crate::env::*;
use crate::primitives::{CONST_INDUCT,CONST_THM,SENTINEL};
use crate::term::{Eval,Term,EMPTY,LOCAL,OPEN,SHIFT};
use crate::{Checked,ErrorKind};

impl Eval<'_> {
    pub fn declaration(&mut self,id:u32,first:bool) -> Checked<()> {
        let decl=self.env.entry(id);
        self.start(decl.row,first)?;
        let ty=self.close(decl.ty,0);
        let sort=self.ensure_sort(ty,0)?;
        if decl.kind()==CONST_THM && !self.univ.zero(sort)? {
            return Err(ErrorKind::ThmTypeIsNotProp);
        }
        if decl.value!=SENTINEL {
            let body=self.close(decl.value,0);
            self.check_term(body,ty,0)?;
        }
        self.measure();
        if self.substitutions>=self.env.substitution_limit {
            #[cfg(feature="trace")] eprintln!("BUDGET {} {} {}",decl.row,self.substitutions,self.env.substitution_limit);
            return Err(ErrorKind::ArenaOom);
        }
        Ok(())
    }

    #[inline]
    pub fn ensure_sort(&mut self,t:Term,d:u16) -> Checked<u32> {
        self.sort_mode::<true>(t,d)
    }
    #[inline]
    pub fn sort_mode<const CHECK:bool>(&mut self,t:Term,d:u16) -> Checked<u32> {
        let ty=self.infer_mode::<CHECK>(t,d)?;
        let w=if ty.kind()==SORT {ty} else {self.whnf(ty,true,d)?};
        if w.kind()!=SORT {return Err(ErrorKind::TypeExpected);}
        self.sort_level(w)
    }

    #[inline(never)]
    fn open_let(&mut self,t:Term,d:u16) -> Checked<Term> {
        #[cfg(feature="trace")] {self.stats[15]+=1;}
        let n=self.node(t);
        let ty=self.close(n.a,t.ctx);
        self.ensure_sort(ty,d+1)?;
        let val=self.close(n.b,t.ctx);
        self.check_term(val,ty,d+1)?;
        // Immutable let entries can occur in a delayed result type. Their
        // values are closed over the older environment and unfold on demand.
        let v=self.fresh(ty,val)?;
        self.enter(n.c,t.ctx,v)
    }

    #[inline]
    fn check_term(&mut self,t:Term,expected:Term,d:u16) -> Checked<()> {
        if matches!(t.kind(),LOCAL|CONST|SORT|NAT|BIG|STR) {
            let ty=self.infer(t,d)?;
            if ty==expected || self.same_closure(ty,expected) {return Ok(());}
            return self.check_eq_scoped(ty,expected,d);
        }
        let saved=self.bound;
        let mark=self.mark();
        let verdict=if matches!(t.kind(),LAM | LET) {
            self.check_loop(t,expected,d)
        } else {
            let ty=self.infer(t,d)?;
            if ty==expected || self.same_closure(ty,expected) || self.equal(ty,expected,d+1)? {Ok(())}
            else {Err(ErrorKind::AppTypeMismatch)}
        };
        self.bound=saved;
        self.release(mark)?;
        verdict
    }
    #[inline(never)]
    fn check_eq_scoped(&mut self,ty:Term,expected:Term,d:u16) -> Checked<()> {
        let saved=self.bound;
        let mark=self.mark();
        let verdict=if self.equal(ty,expected,d+1)? {Ok(())} else {Err(ErrorKind::AppTypeMismatch)};
        self.bound=saved;
        self.release(mark)?;
        verdict
    }
    #[inline(never)]
    fn check_loop(&mut self,mut t:Term,mut expected:Term,d:u16) -> Checked<()> {
        #[cfg(feature="trace")] {self.stats[2]+=1;}
        self.step(d)?;
        t=self.canonical(t);
        expected=self.canonical(expected);
        let original=t;
        let initial_type=expected;
        if t.kind()==LAM {
            if let Some(prior)=self.checked.get(t,false) {
                if self.same_closure(prior,expected) || self.equal(t.inferred_pi(),expected,d+1)? {return Ok(());}
                return Err(ErrorKind::DeclTypeMismatch);
            }
        }
        loop {
            match t.kind() {
                LAM => {
                    #[cfg(feature="trace")] {self.stats[9]+=1; if let Some(v)=&mut self.hist {v[t.index() as usize][0]+=1;}}
                    let pi=if expected.kind()==PI {expected} else {self.whnf(expected,true,d+1)?};
                    if pi.kind()!=PI {return Err(ErrorKind::FunExpected);}
                    let n=self.node(t);
                    let pn=self.node(pi);
                    let dom=self.close(n.a,t.ctx);
                    let other=self.close(pn.a,pi.ctx);
                    if !self.same_closure(dom,other) {
                        self.ensure_sort(dom,d+1)?;
                        if !self.equal(dom,other,d+1)? {return Err(ErrorKind::DeclTypeMismatch);}
                    }
                    let x=self.open_binder(dom,n.b,pn.b)?;
                    t=self.enter(n.b,t.ctx,x)?;
                    expected=self.codomain_node(pi,pn,x,d+1)?;
                    self.visited+=1;
                }
                LET => {t=self.open_let(t,d+1)?;self.visited+=1;}
                _ => {
                    let ty=self.infer(t,d)?;
                    if ty==expected || self.equal(ty,expected,d+1)? {
                        // The saved domain is used for exact comparisons
                        // only. Conversion synthesizes a Pi from the checked
                        // lambda in the new context.
                        if original.kind()==LAM {self.checked.put(original,false,initial_type);}
                        return Ok(());
                    }
                    return Err(ErrorKind::AppTypeMismatch);
                }
            }
            self.step(d)?;
        }
    }

    #[inline]
    pub fn codomain(&mut self,pi:Term,x:Term,d:u16) -> Checked<Term> {
        self.codomain_node(pi,self.node(pi),x,d)
    }
    #[inline]
    fn codomain_node(&mut self,pi:Term,pn:Node,x:Term,d:u16) -> Checked<Term> {
        // Type synthesis for a lambda runs under a variable of its
        // *declared* domain. Substituting an argument before synthesis
        // can otherwise return the argument's own, merely convertible
        // type. Preserve the domain in a local and unfold its value on
        // demand, as for an ordinary let.
        let x=if pi.dynamic() && x!=EMPTY {
            let b=pn.b;
            let uses0=b==0 || (b>=1<<SHIFT && b&OPEN!=0 && self.env.meta(b).free&1!=0);
            if !uses0 {EMPTY}
            else {
                let dom=self.close(pn.a,pi.ctx);
                if x.kind()==LOCAL && self.same_closure(dom,self.local(x).ty) {x}
                else {self.fresh(dom,x)?}
            }
        } else {x};
        let body=self.enter(pn.b,pi.ctx,x)?;
        if pi.dynamic() {#[cfg(feature="trace")] {self.stats[10]+=1; if let Some(v)=&mut self.hist {v[pi.index() as usize][1]+=1;}} self.known_type(body,d+1)} else {Ok(body)}
    }

    #[inline]
    pub fn infer(&mut self,t:Term,d:u16) -> Checked<Term> {
        self.infer_mode::<true>(t,d)
    }
    // Type synthesis for operands of conversion. All inputs are subterms
    // of previously checked types or substitution instances of those types.
    // This cache must never satisfy a request to validate an input term.
    #[inline]
    pub fn known_type(&mut self,t:Term,d:u16) -> Checked<Term> {
        self.infer_mode::<false>(t,d)
    }
    #[inline(never)]
    fn infer_mode<const CHECK:bool>(&mut self,t:Term,d:u16) -> Checked<Term> {
        #[cfg(feature="trace")] {self.stats[1]+=1; if !CHECK {self.stats[16]+=1;}}
        self.step(d)?;
        self.visited+=1;
        let k=t.kind();
        let cache=if k==APP {
            if !t.dynamic() && !self.node(t).multi_ref() {
                #[cfg(feature="trace")] if let Some(v)=&mut self.hist {v[t.index() as usize][2]+=1;}
                return self.infer_app::<CHECK>(t,d);
            }
            true
        } else if k==CONST {
            let (entry,c)=self.inst_entry(t)?;
            return Ok(self.close(entry.ty,c));
        } else if k==LOCAL {
            return Ok(self.local(t).ty);
        } else if k==PI {
            t.dynamic() || self.node(t).multi_ref()
        } else if k==LAM {
            if !CHECK {
                #[cfg(feature="trace")] {self.stats[14]+=1;}
                return Ok(t.inferred_pi());
            }
            t.dynamic() || self.node(t).multi_ref()
        } else if k==SORT {
            let l=self.sort_level(t)?;
            return self.univ.succ(l).map(Term::sort);
        } else if k==LET || k==PROJ {
            true
        } else if k==NAT || k==BIG {
            return Ok(Term::constant(self.env.builtins.nat));
        } else if k==STR {
            return Ok(Term::constant(self.env.builtins.string));
        } else {
            return Err(ErrorKind::MalformedIr);
        };
        if !cache {
            #[cfg(feature="trace")] if let Some(v)=&mut self.hist {v[t.index() as usize][2]+=1;}
            return self.infer_slow::<CHECK>(t,d);
        }
        let t=self.canonical(t);
        if let Some(ty)=self.infer_memo.get_infer(t,CHECK) {return Ok(ty);}
        #[cfg(feature="trace")] if let Some(v)=&mut self.hist {v[t.index() as usize][2]+=1;}
        let ty=self.infer_slow::<CHECK>(t,d)?;
        self.infer_memo.put_infer(t,CHECK,ty);
        Ok(ty)
    }

    #[inline(never)]
    fn infer_slow<const CHECK:bool>(&mut self,t:Term,d:u16) -> Checked<Term> {
        match t.kind() {
            APP => self.infer_app::<CHECK>(t,d),
            PI | LAM => {
                #[cfg(feature="trace")] {self.stats[13+usize::from(t.kind()==LAM)]+=1;}
                let n=self.node(t);
                let dom=self.close(n.a,t.ctx);
                let l=self.sort_mode::<CHECK>(dom,d+1)?;
                let scope=self.bound;
                let x=self.open_binder(dom,n.b,n.b)?;
                let result=if t.kind()==LAM {
                    let b=self.enter(n.b,t.ctx,x)?;
                    self.infer(b,d+1)?;
                    // The body has been checked with a fresh neutral variable.
                    // Substitution commutes with typing up to conversion.
                    Ok(t.inferred_pi())
                } else {
                    let b=self.codomain_node(t,n,x,d+1)?;
                    let r=self.sort_mode::<CHECK>(b,d+1)?;
                    self.univ.imax(l,r).map(Term::sort)
                };
                self.bound=scope;
                result
            }
            LET => {
                let body=if CHECK {self.open_let(t,d+1)?} else {
                    let n=self.node(t);
                    let x=self.fresh(self.close(n.a,t.ctx),self.close(n.b,t.ctx))?;
                    self.enter(n.c,t.ctx,x)?
                };
                self.infer_mode::<CHECK>(body,d+1)
            }
            PROJ => self.infer_projection::<CHECK>(t,d+1),
            _ => Err(ErrorKind::MalformedIr)
        }
    }

    // Peel complete application spines without a native frame per
    // argument. Stop at a previously checked prefix and cache each new
    // prefix in its own checking mode.
    #[inline(never)]
    fn infer_app<const CHECK:bool>(&mut self,t:Term,d:u16) -> Checked<Term> {
        let mut stack=[(EMPTY,EMPTY);16];
        let mut n=0;
        let mut cache_mask=0u16;
        let mut f=t;
        let mut ty=loop {
            let (fun,x)=self.pair(f);
            stack[n]=(f,x);
            n+=1;
            f=fun;
            let fk=f.kind();
            if fk!=APP || n==stack.len() {
                break match fk {
                    CONST => {
                        #[cfg(feature="trace")] {self.stats[1]+=1; if !CHECK {self.stats[16]+=1;}}
                        self.step(d+1)?;
                        self.visited+=1;
                        let (entry,c)=self.inst_entry(f)?;
                        self.close(entry.ty,c)
                    }
                    LOCAL => {
                        #[cfg(feature="trace")] {self.stats[1]+=1; if !CHECK {self.stats[16]+=1;}}
                        self.step(d+1)?;
                        self.visited+=1;
                        self.local(f).ty
                    }
                    _ => self.infer_mode::<CHECK>(f,d+1)?,
                };
            }
            self.step(d)?;
            self.visited+=1;
            if f.dynamic() || self.node(f).multi_ref() {
                cache_mask|=1<<n;
                f=self.canonical(f);
                if let Some(found)=self.infer_memo.get_infer(f,CHECK) {break found;}
            }
        };
        for i in (0..n).rev() {
            let (app,x)=stack[i];
            let pi=if ty.kind()==PI {ty} else {self.whnf(ty,true,d+1)?};
            if pi.kind()!=PI {return Err(ErrorKind::FunExpected);}
            let pn=self.node(pi);
            if CHECK {
                let domain=pn.a;
                if i+1<n {self.charge(domain);}
                let dom=self.close(domain,pi.ctx);
                if x.kind()==LOCAL {
                    #[cfg(feature="trace")] {self.stats[1]+=1;}
                    self.step(d+1)?;
                    self.visited+=1;
                    let aty=self.local(x).ty;
                    if aty!=dom && !self.same_closure(aty,dom) {
                        self.check_eq_scoped(aty,dom,d+1)?;
                    }
                } else {
                    self.check_term(x,dom,d+1)?;
                }
            }
            let codomain=pn.b;
            ty=self.codomain_node(pi,pn,x,d+1)?;
            if i==0 || ty.kind()!=PI {self.charge(codomain);}
            if cache_mask&(1<<i)!=0 {self.infer_memo.put_infer(app,CHECK,ty);}
        }
        Ok(ty)
    }

    #[inline(never)]
    fn infer_projection<const CHECK:bool>(&mut self,t:Term,d:u16) -> Checked<Term> {
        let (id,field,s)=self.projection(t);
        let entry=self.env.entry(id);
        if entry.kind()!=CONST_INDUCT {return Err(ErrorKind::InvalidProj);}
        let ind=&self.env.ind[entry.value as usize];
        if ind.ctor==0 || field>=ind.fields {return Err(ErrorKind::InvalidProj);}
        let ty=self.infer_mode::<CHECK>(s,d+1)?;
        let ty=self.whnf(ty,true,d+1)?;
        let mut spine=crate::reduce::Spine::new();
        self.spine_into(ty,&mut spine)?;
        if spine.head.kind()!=CONST || self.slot(spine.head)!=id || spine.len()!=ind.params as usize {
            return Err(ErrorKind::InvalidProj);
        }
        let ctx=self.instance(spine.head)?;
        let ctor=self.env.entry(ind.ctor);
        let mut p=self.close(ctor.ty,ctx);
        for i in 0..=ind.params+field {
            if p.kind()!=PI {p=self.whnf(p,true,d+1)?;}
            if p.kind()!=PI {return Err(ErrorKind::InvalidProj);}
            if i==ind.params+field {break;}
            let x=if i<ind.params {spine.arg(i as usize)} else {self.project(id,i-ind.params,s)?};
            p=self.codomain(p,x,d+1)?;
        }
        let field_ty=self.close(self.node(p).a,p.ctx);
        if ind.prop {
            let l=self.ensure_sort(field_ty,d+1)?;
            if !self.univ.zero(l)? {return Err(ErrorKind::InvalidProj);}
        }
        Ok(field_ty)
    }
}
