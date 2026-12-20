//! Compile a simple case split from its *actual* scalar-generated rules.
//! A candidate is a lambda telescope with an unindexed eliminator as its
//! body. Each rule must beta-reduce to one outer variable applied to the
//! constructor fields exactly once, in order. A name is never a certificate.
use crate::env::*;
use crate::primitives::{CONST_CTOR, CONST_DEF, CONST_INDUCT, CONST_REC, SENTINEL};

pub(crate) struct Cases {
    pub width:u32,
    pub major:u32,
    pub body:u32,
    pub ind:u32,
    pub branches:Box<[Branch]>,
}

pub(crate) struct Branch {
    pub ctor:u32,
    pub minor:u32,
    pub body:u32,
    pub tail:u32,
}

// All indices in this pass precede packing of child references.
impl SharedEnv {
    fn apps(&self,mut i:u32) -> Option<(Node,Vec<u32>)> {
        let mut args=Vec::new();
        let mut node=self.node(i);
        while node.tag==APP {
            if args.len()==63 {return None;}
            args.push(node.b);
            i=node.a;
            node=self.node(i);
        }
        args.reverse();
        Some((node,args))
    }

    fn lambdas(&self,mut i:u32,limit:u32)->(u32,u32) {
        let mut width=0;
        while width<limit {
            let n=self.node(i);
            if n.tag!=LAM {break;}
            i=n.b;
            width+=1;
        }
        (i,width)
    }

    fn forwarded(&self,rule:&Rule,width:u32,prefix:&[u32]) -> Option<Branch> {
        let k=prefix.len() as u32 + rule.fields;
        if k>=64 {return None;}
        let (body,binders)=self.lambdas(rule.rhs,k);
        if binders!=k {return None;}
        let (head,args)=self.apps(body)?;
        // prefix arguments are followed by the fields. This variable
        // must select a recursor argument, never a constructor field.
        if head.tag!=VAR || head.a<rule.fields || head.a>=k {return None;}
        let selected=prefix[(k-head.a-1) as usize];
        let (tail,n)=self.lambdas(selected,args.len() as u32);
        let (minor,forward)=self.apps(tail)?;
        if minor.tag!=VAR || minor.a<n || minor.a>=width+n {return None;}
        if forward.len()+args.len()-n as usize!=rule.fields as usize {return None;}
        // The consumed arguments substitute into the forwarding lambda.
        // Unconsumed ones are applied unchanged. A recursive hypothesis
        // may be discarded, but none can reach the result.
        let field=|i:u32| {
            let arg=self.node(i);
            if arg.tag==VAR && arg.a<rule.fields {Some(rule.fields-1-arg.a)} else {None}
        };
        let mut j=0;
        for i in forward {
            let var=self.node(i);
            if var.tag!=VAR || var.a>=n || field(args[(n-1-var.a) as usize])!=Some(j) {return None;}
            j+=1;
        }
        for &i in &args[n as usize..] {
            if field(i)!=Some(j) {return None;}
            j+=1;
        }
        Some(Branch {ctor:rule.ctor,minor:width+n-1-minor.a,body,tail:if n==0 {SENTINEL} else {tail}})
    }

    fn split(&self,id:u32)->Option<Cases> {
        let e=self.entry(id);
        if e.kind()!=CONST_DEF || !e.is_safe() || e.value==SENTINEL {return None;}
        let (body,width)=self.lambdas(e.value,63);
        if width==0 || self.node(body).tag!=APP {return None;}
        let (head,spine)=self.apps(body)?;
        if head.tag!=CONST {return None;}
        let entry=self.entry(head.a);
        if entry.kind()!=CONST_REC || !entry.is_safe() || entry.row>=e.row {return None;}
        let rec=&self.rec[entry.value as usize];
        if rec.major!=rec.prefix || rec.k_type!=SENTINEL || rec.rules.is_empty()
            || spine.len()!=rec.major as usize+1 {return None;}
        let ind=self.entry(rec.ind);
        if ind.kind()!=CONST_INDUCT || !self.ind[ind.value as usize].positive_sort {return None;}
        let major=self.node(spine[rec.major as usize]);
        if major.tag!=VAR || major.a>=width {return None;}
        let mut branches=Vec::with_capacity(rec.rules.len());
        for rule in &rec.rules {
            let entry=self.entry(rule.ctor);
            if entry.kind()!=CONST_CTOR {return None;}
            let c=self.ctor[entry.value as usize];
            if c.ind!=rec.ind || c.fields!=rule.fields {return None;}
            branches.push(self.forwarded(rule,width,&spine[..rec.prefix as usize])?);
        }
        Some(Cases {width,major:width-1-major.a,body,ind:rec.ind,branches:branches.into_boxed_slice()})
    }

    pub fn compile_cases(&mut self) {
        for i in 1..self.entries.len() {
            if let Some(cases)=self.split(i as u32) {
                self.cases.push(cases);
                self.entries[i].cases=self.cases.len() as u32;
            }
        }
    }
}

#[cfg(test)]
#[path = "cases_tests.rs"]
mod tests;
