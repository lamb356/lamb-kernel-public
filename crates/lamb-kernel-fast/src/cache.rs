//! Two ways per cache line. Every hit compares the full key, even when
//! hashes collide. No PLRU, timestamp or counter is stored in the cache line.
use crate::term::Term;

#[derive(Clone,Copy,Default)]
struct Way {
    a:Term,
    b:Term,
    value:Term,
    signature:u64,
}

#[derive(Clone,Copy,Default)]
#[repr(align(64))]
struct Set([Way;2]);
const _: () = assert!(std::mem::size_of::<Set>()==64);

#[derive(Default,Clone,Copy,Debug)]
pub(crate) struct Counts {
    pub hits:u64,
    pub misses:u64,
    pub evictions:u64,
}

pub(crate) struct Memo {
    sets:Box<[Set]>,
    generation:u32,
    mask:usize,
    pub counts:Counts,
}

#[inline]
pub(crate) fn hash(a:Term,b:Term) -> u64 {
    let x = a.bits().wrapping_mul(0x9e37_79b1_85eb_ca87);
    let y = b.bits().wrapping_mul(0xc2b2_ae3d_27d4_eb4f);
    (x ^ y.rotate_left(29)).wrapping_mul(0x1656_67b1_9e37_79f9)
}

#[inline]
fn signature(generation:u32,key:u64) -> u64 {
    (generation as u64)<<32 | ((key^(key>>32)) as u32 as u64)
}

impl Memo {
    pub fn new(pow:u32) -> Self {
        let len = 1usize << pow;
        Memo {sets:vec![Set::default();len].into_boxed_slice(),generation:1,mask:len-1,counts:Counts::default()}
    }

    #[inline]
    pub fn reset(&mut self) {
        self.generation = self.generation.wrapping_add(1);
        if self.generation==0 {
            self.sets.fill(Set::default());
            self.generation=1;
        }
    }

    #[inline(always)]
    pub fn get(&mut self,a:Term,b:Term) -> Option<Term> {
        let key = hash(a,b);
        let sig = signature(self.generation,key);
        let set = &self.sets[(key >> 32) as usize & self.mask].0;
        let a_bits = a.bits();
        let b_bits = b.bits();
        if set[0].signature==sig && set[0].a.bits()==a_bits && set[0].b.bits()==b_bits {
            self.counts.hits+=1;
            return Some(set[0].value);
        }
        if set[1].signature==sig && set[1].a.bits()==a_bits && set[1].b.bits()==b_bits {
            self.counts.hits+=1;
            return Some(set[1].value);
        }
        self.counts.misses+=1;
        None
    }

    #[inline]
    pub fn put(&mut self,a:Term,b:Term,value:Term) {
        let key = hash(a,b);
        let gen = self.generation as u64;
        let sig = signature(self.generation,key);
        let a_bits = a.bits();
        let b_bits = b.bits();
        let set = &mut self.sets[(key >> 32) as usize & self.mask].0;
        let way = if set[0].signature==sig && set[0].a.bits()==a_bits && set[0].b.bits()==b_bits {0}
                  else if set[1].signature==sig && set[1].a.bits()==a_bits && set[1].b.bits()==b_bits {1}
                  else if set[0].signature>>32!=gen {0}
                  else if set[1].signature>>32!=gen {1}
                  else {self.counts.evictions+=1; (key>>63) as usize};
        set[way]=Way {a,b,value,signature:sig};
    }

    pub fn retain(&mut self,keep:impl Fn(Term)->bool) {
        let gen = self.generation as u64;
        for set in &mut self.sets {
            for w in &mut set.0 {
                if w.signature>>32==gen && !(keep(w.a) && keep(w.b) && keep(w.value)) {
                    w.signature=0;
                }
            }
        }
    }

    pub fn words(&self) -> usize {self.sets.len()*16}
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn one_set_two_ways_and_reuse() {
        let mut table=Memo::new(0);
        let a=Term::nat(1);
        let b=Term::nat(2);
        table.put(a,b,a);
        table.put(b,a,b);
        assert_eq!(table.get(a,b),Some(a));
        assert_eq!(table.get(b,a),Some(b));
        assert_eq!(table.get(a,a),None);
        table.put(a,a,b);
        assert_eq!(table.counts.evictions,1);
        table.reset();
        assert_eq!(table.get(a,a),None);
        table.generation=u32::MAX;
        table.reset();
        assert_eq!(table.get(a,b),None);
    }
}


// An inference or reduction cache has one operand and one mode bit.
// Every frame and dynamic handle is below 2^16. Values, including large
// numerals, retain all 64 bits. Bypass the cache for larger operands.
// Four ways share a single 64-byte cache line.
#[derive(Clone,Copy,Default)]
struct Entry {
    key:u64,
    result:Term,
}

#[derive(Clone,Copy,Default)]
#[repr(align(64))]
struct Bucket([Entry;4]);
const _:()=assert!(std::mem::size_of::<Bucket>()==64);

pub(crate) struct Unary {
    sets:Box<[Bucket]>,
    mask:usize,
    epoch:u64,
    pub counts:Counts,
}

impl Unary {
    const MODE:u64=1<<48;
    const NO_NAT_ADD:u64=1<<49;
    const NEXT:u64=1<<50;

    pub fn new(power:u32)->Self {
        let n=1usize<<power.saturating_sub(1);
        Self {sets:vec![Bucket::default();n].into_boxed_slice(),mask:n-1,epoch:Self::NEXT,counts:Counts::default()}
    }

    #[inline]
    pub fn reset(&mut self) {
        self.epoch=self.epoch.wrapping_add(Self::NEXT);
        if self.epoch==0 {
            self.sets.fill(Bucket::default());
            self.epoch=Self::NEXT;
        }
    }

    #[inline(always)]
    fn address_ex(&self,t:Term,mode:bool,no_nat_add:bool)->(u64,u64) {
        let key=t.bits()|(if mode {Self::MODE} else {0})|(if no_nat_add {Self::NO_NAT_ADD} else {0});
        (key|self.epoch,key.wrapping_mul(0x9e3779b185ebca87).rotate_right(19))
    }

    #[inline(always)]
    #[allow(dead_code)]
    pub fn get(&mut self,t:Term,mode:bool)->Option<Term> {
        self.get_ex(t,mode,false)
    }

    #[inline(always)]
    pub fn get_ex(&mut self,t:Term,mode:bool,no_nat_add:bool)->Option<Term> {
        if t.ctx<1<<16 {
            let (key,hash)=self.address_ex(t,mode,no_nat_add);
            let set=&self.sets[(hash>>32) as usize & self.mask].0;
            let [e0,e1,e2,e3]=*set;
            let mut hit=false;
            let mut r=Term::default();
            if e0.key==key {hit=true;r=e0.result;}
            if e1.key==key {hit=true;r=e1.result;}
            if e2.key==key {hit=true;r=e2.result;}
            if e3.key==key {hit=true;r=e3.result;}
            if hit {self.counts.hits+=1;return Some(r);}
        }
        self.counts.misses+=1;
        None
    }

    #[inline]
    #[allow(dead_code)]
    pub fn put(&mut self,t:Term,mode:bool,result:Term) {
        self.put_ex(t,mode,false,result);
    }

    #[inline]
    pub fn put_ex(&mut self,t:Term,mode:bool,no_nat_add:bool,result:Term) {
        if t.ctx>=1<<16 {return;}
        let (key,hash)=self.address_ex(t,mode,no_nat_add);
        let epoch=self.epoch;
        let set=&mut self.sets[(hash>>32) as usize & self.mask].0;
        let mut free=usize::MAX;
        for (i,e) in set.iter().enumerate() {
            if e.key==key {
                set[i].result=result;
                return;
            }
            if free==usize::MAX && e.key<epoch {free=i;}
        }
        let way=if free!=usize::MAX {free} else {self.counts.evictions+=1;(hash>>62) as usize};
        set[way]=Entry {key,result};
    }

    // Inference cache: a checked entry (MODE bit = 1) validates the term and
    // computes the same type as known_type (MODE bit = 0), so checked=true
    // satisfies both queries from a single deduplicated slot.
    #[inline(always)]
    pub fn get_infer(&mut self,t:Term,require_checked:bool)->Option<Term> {
        if t.ctx<1<<16 {
            let bits=t.bits();
            let key_base=bits|self.epoch;
            let hash=bits.wrapping_mul(0x9e3779b185ebca87).rotate_right(19);
            let set=&self.sets[(hash>>32) as usize & self.mask].0;
            let [e0,e1,e2,e3]=*set;
            let mut k=0u64;
            let mut r=Term::default();
            if (e0.key&!Self::MODE)==key_base {k=e0.key;r=e0.result;}
            if (e1.key&!Self::MODE)==key_base {k=e1.key;r=e1.result;}
            if (e2.key&!Self::MODE)==key_base {k=e2.key;r=e2.result;}
            if (e3.key&!Self::MODE)==key_base {k=e3.key;r=e3.result;}
            if k!=0 && (!require_checked || (k&Self::MODE)!=0) {
                self.counts.hits+=1;
                return Some(r);
            }
        }
        self.counts.misses+=1;
        None
    }

    #[inline]
    pub fn put_infer(&mut self,t:Term,checked:bool,result:Term) {
        if t.ctx>=1<<16 {return;}
        let bits=t.bits();
        let epoch=self.epoch;
        let key_base=bits|epoch;
        let key=key_base|(u64::from(checked)<<48);
        let hash=bits.wrapping_mul(0x9e3779b185ebca87).rotate_right(19);
        let set=&mut self.sets[(hash>>32) as usize & self.mask].0;
        let mut free=usize::MAX;
        for (i,e) in set.iter().enumerate() {
            if (e.key&!Self::MODE)==key_base {
                // Never downgrade a checked entry to an unchecked known_type entry.
                if checked || (e.key&Self::MODE)==0 {
                    set[i]=Entry {key,result};
                }
                return;
            }
            if free==usize::MAX && e.key<epoch {free=i;}
        }
        let way=if free!=usize::MAX {free} else {self.counts.evictions+=1;(hash>>62) as usize};
        set[way]=Entry {key,result};
    }

    pub fn retain(&mut self,keep:impl Fn(Term)->bool) {
        let epoch=self.epoch;
        for set in &mut self.sets {
            for e in &mut set.0 {
                if e.key>=epoch && !(keep(Term::operand(e.key)) && keep(e.result)) {
                    e.key=0;
                }
            }
        }
    }
    pub fn words(&self)->usize {self.sets.len()*16}
}

#[test]
fn mode_and_epoch_are_part_of_the_unary_key() {
    let mut m=Unary::new(0);
    let key=Term::nat(65535);
    let out=Term::nat(u32::MAX);
    m.put(key,true,out);
    m.put(key,false,key);
    assert_eq!(m.get(key,true),Some(out));
    assert_eq!(m.get(key,false),Some(key));
    m.put(key,true,key);
    assert_eq!(m.counts.evictions,0);
    assert_eq!(m.get(key,true),Some(key));
    m.put(key,true,out);
    assert_eq!(m.get(Term::nat(131071),false),None);
    m.put(Term::nat(131071),false,out);
    assert_eq!(m.get(key,true),Some(out));
    m.retain(|v|v!=out);
    assert_eq!(m.get(key,true),None);
    assert_eq!(m.get(key,false),Some(key));
    m.epoch=u64::MAX&!(Unary::NEXT-1);
    m.reset();
    assert_eq!(m.get(key,false),None);

    let mut inf=Unary::new(0);
    inf.put_infer(key,false,key);
    assert_eq!(inf.get_infer(key,false),Some(key));
    assert_eq!(inf.get_infer(key,true),None);
    inf.put_infer(key,true,out);
    assert_eq!(inf.counts.evictions,0);
    assert_eq!(inf.get_infer(key,true),Some(out));
    assert_eq!(inf.get_infer(key,false),Some(out));
    inf.put_infer(key,false,key);
    assert_eq!(inf.get_infer(key,true),Some(out));
}

// Two 48-bit closure handles, a 16-bit generation, and explicit strict/proof
// verdict bits fit in two machine words; four ways share one 64-byte line.
// Pairs are canonicalized so a.bits() <= b.bits(). Sound implications:
//   strict == true  => proof == true
//   proof  == false => strict == false
#[derive(Clone,Copy,Default)]
#[repr(align(64))]
struct Comparisons([(u64,u64);4]);
const _:()=assert!(std::mem::size_of::<Comparisons>()==64);

pub(crate) struct Equality {
    sets:Box<[Comparisons]>,
    mask:usize,
    epoch:u64,
    pub counts:Counts,
}

impl Equality {
    const NEXT:u64=1<<48;
    const HANDLE_MASK:u64=(1<<48)-1;
    const STRICT_KNOWN:u64=1<<48;
    const STRICT_VAL:u64=1<<49;
    const PROOF_KNOWN:u64=1<<50;
    const PROOF_VAL:u64=1<<51;

    pub fn new(power:u32)->Self {
        let n=1usize<<power.saturating_sub(1);
        Self {sets:vec![Comparisons::default();n].into_boxed_slice(),mask:n-1,epoch:Self::NEXT,counts:Counts::default()}
    }

    #[inline]
    pub fn reset(&mut self) {
        self.epoch=self.epoch.wrapping_add(Self::NEXT);
        if self.epoch==0 {
            self.sets.fill(Comparisons::default());
            self.epoch=Self::NEXT;
        }
    }

    #[inline(always)]
    fn canon(a:Term,b:Term)->(Term,Term) {
        if a.bits()<=b.bits() {(a,b)} else {(b,a)}
    }

    #[cfg(test)]
    #[inline(always)]
    pub fn get(&mut self,a:Term,b:Term)->Option<bool> {
        self.get_mode(a,b,false)
    }

    #[cfg(test)]
    #[inline]
    pub fn put(&mut self,a:Term,b:Term,result:bool) {
        self.put_mode(a,b,false,result);
    }

    #[inline(always)]
    pub fn get_mode(&mut self,a:Term,b:Term,proof:bool)->Option<bool> {
        if a.ctx|b.ctx<1<<16 {
            let (a,b)=Self::canon(a,b);
            let index=(hash(a,b)>>32) as usize & self.mask;
            let key=a.bits()|self.epoch;
            let bb=b.bits();
            let known=if proof {Self::PROOF_KNOWN} else {Self::STRICT_KNOWN};
            let val=if proof {Self::PROOF_VAL} else {Self::STRICT_VAL};
            let set=&self.sets[index].0;
            let [p0,p1,p2,p3]=*set;
            let mut r=0u64;
            if p0.0==key && (p0.1&Self::HANDLE_MASK)==bb {r=p0.1;}
            if p1.0==key && (p1.1&Self::HANDLE_MASK)==bb {r=p1.1;}
            if p2.0==key && (p2.1&Self::HANDLE_MASK)==bb {r=p2.1;}
            if p3.0==key && (p3.1&Self::HANDLE_MASK)==bb {r=p3.1;}
            if (r&known)!=0 {
                self.counts.hits+=1;
                return Some((r&val)!=0);
            }
        }
        self.counts.misses+=1;
        None
    }

    #[inline]
    pub fn put_mode(&mut self,a:Term,b:Term,proof:bool,result:bool) {
        if a.ctx|b.ctx>=1<<16 {return;}
        let (a,b)=Self::canon(a,b);
        let h=hash(a,b);
        let epoch=self.epoch;
        let key=a.bits()|epoch;
        let bb=b.bits();
        let flags=match (proof,result) {
            (false,true)=>Self::STRICT_KNOWN|Self::STRICT_VAL|Self::PROOF_KNOWN|Self::PROOF_VAL,
            (false,false)=>Self::STRICT_KNOWN,
            (true,false)=>Self::PROOF_KNOWN|Self::STRICT_KNOWN,
            (true,true)=>Self::PROOF_KNOWN|Self::PROOF_VAL,
        };
        let set=&mut self.sets[(h>>32) as usize & self.mask].0;
        let mut free=usize::MAX;
        for (i,&(l,r)) in set.iter().enumerate() {
            if l==key && (r&Self::HANDLE_MASK)==bb {
                set[i].1=r|flags;
                return;
            }
            if free==usize::MAX && l<epoch {free=i;}
        }
        let way=if free!=usize::MAX {free} else {self.counts.evictions+=1;(h>>62) as usize};
        set[way]=(key,bb|flags);
    }

    pub fn retain(&mut self,keep:impl Fn(Term)->bool) {
        let epoch=self.epoch;
        for set in &mut self.sets {
            for (l,r) in &mut set.0 {
                if *l>=epoch && !(keep(Term::operand(*l)) && keep(Term::operand(*r))) {
                    *l=0;
                }
            }
        }
    }
    pub fn words(&self)->usize {self.sets.len()*16}
}

#[test]
fn equality_retains_only_complete_pairs() {
    let mut m=Equality::new(0);
    let a=Term::nat(65535);
    let b=Term::nat(0);
    // proof=true leaves strict unknown; strict=false updates in place without evicting.
    m.put_mode(a,b,true,true);
    assert_eq!(m.get_mode(b,a,true),Some(true));
    assert_eq!(m.get_mode(a,b,false),None);
    m.put_mode(b,a,false,false);
    assert_eq!(m.counts.evictions,0);
    assert_eq!(m.get_mode(a,b,true),Some(true));
    assert_eq!(m.get_mode(a,b,false),Some(false));
    // strict=true implies proof=true; proof=false implies strict=false.
    let c=Term::nat(1);
    let d=Term::nat(2);
    m.put_mode(c,d,false,true);
    assert_eq!(m.get_mode(d,c,true),Some(true));
    assert_eq!(m.get_mode(c,d,false),Some(true));
    let e=Term::nat(3);
    let f=Term::nat(4);
    m.put_mode(e,f,true,false);
    assert_eq!(m.get_mode(f,e,false),Some(false));
    assert_eq!(m.get_mode(e,f,true),Some(false));
    assert_eq!(m.get_mode(Term::nat(131071),b,true),None);
    assert_eq!(m.get_mode(a,Term::nat(65536),false),None);
    m.retain(|t|t==b);
    assert_eq!(m.get_mode(a,b,true),None);
    assert_eq!(m.get_mode(b,a,false),None);
    m.put_mode(b,a,false,true);
    m.epoch=u64::MAX&!(Equality::NEXT-1);
    m.reset();
    assert_eq!(m.get_mode(b,a,true),None);
}
