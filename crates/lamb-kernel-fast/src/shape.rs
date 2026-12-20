//! Hash-cons open expression templates modulo weakening. The ordered list
//! of free binder indices is kept separately. A candidate template match
//! must use the same variables in both children, at exactly the same
//! positions in that list. Hash collisions can only prevent sharing.
use crate::env::{SharedEnv,APP,LAM,PI,VAR};

// Project a subset of live indices onto their ranks in the parent.
// This is the portable scalar version of a parallel bit extract.
fn ranks(mut subset:u64,all:u64) -> u64 {
    if subset==0 {return 0;}
    if subset==all {return (1u64<<all.count_ones())-1;}
    if subset&(subset-1)==0 {return 1u64<<(all&(subset-1)).count_ones();}
    let mut out=0;
    while subset!=0 {
        let mask=subset & subset.wrapping_neg();
        out|=1<<(all & (mask-1)).count_ones();
        subset&=subset-1;
    }
    out
}

impl SharedEnv {
    pub fn templates(&mut self) {
        let n=self.nodes.len();
        // Skip closed nodes (loose==0) so they never pollute lookup or evict
        // open templates. High 6 bits of each u32 slot hold a hash tag to skip
        // 63/64 collisions before chasing self.nodes[other]/self.meta[other].
        let size=n.next_power_of_two().clamp(32,1<<17);
        let mask=size-1;
        let mut lookup=vec![u32::MAX;size];
        let mut var=u32::MAX;
        for i in 0..n {
            let node=self.nodes[i];
            let id=i as u32;
            if node.tag==VAR && node.loose<64 {
                var=var.min(id);
                self.meta[i].shape=var;
                continue;
            }
            if node.loose==0 || node.loose>=64 || !matches!(node.tag,APP|LAM|PI) {
                self.meta[i].shape=id;
                continue;
            }
            let x=self.meta[node.a as usize].shape;
            let y=self.meta[node.b as usize].shape;
            let h=x.wrapping_mul(0x9e3779b1)^y.wrapping_mul(0x85ebca77)^u32::from(node.tag);
            // 6-bit tag above 25-bit node id; cap at 0x7e so packed != u32::MAX.
            let tag=(h>>25)&0x7e;
            let packed=id|(tag<<25);
            let slot=&mut lookup[(h as usize)&mask];
            let entry=*slot;
            if entry!=u32::MAX && (entry>>25)==tag {
                let other=entry&((1<<25)-1);
                let old=self.nodes[other as usize];
                if old.tag==node.tag && self.meta[old.a as usize].shape==x && self.meta[old.b as usize].shape==y {
                    let am=self.meta[i].free;
                    let bm=self.meta[other as usize].free;
                    let a0=self.meta[node.a as usize].free;
                    let b0=self.meta[old.a as usize].free;
                    let a1=self.meta[node.b as usize].free;
                    let b1=self.meta[old.b as usize].free;
                    let bind=u64::from(node.tag!=APP);
                    let matched=if am==bm {
                        a0==b0 && (a1>>bind)==(b1>>bind)
                    } else {
                        am.count_ones()==bm.count_ones() && a1&bind==b1&bind
                            && a0.count_ones()==b0.count_ones()
                            && (a1>>bind).count_ones()==(b1>>bind).count_ones()
                            && ranks(a0,am)==ranks(b0,bm) && ranks(a1>>bind,am)==ranks(b1>>bind,bm)
                    };
                    if matched {
                        self.meta[i].shape=other;
                        continue;
                    }
                }
            }
            *slot=packed;
            self.meta[i].shape=id;
        }
    }
}

#[cfg(test)]
#[path = "shape_tests.rs"]
mod tests;
