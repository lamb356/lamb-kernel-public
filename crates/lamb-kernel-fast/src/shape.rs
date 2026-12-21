//! Hash-cons open expression templates modulo weakening. The ordered list
//! of free binder indices is kept separately. A candidate template match
//! must use the same variables in both children, at exactly the same
//! positions in that list. Hash collisions can only prevent sharing.
use crate::env::{SharedEnv,APP,LAM,LET,PI,PROJ,VAR};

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
        // 4-way set-associative lookup (up to 2 MiB for >262K-node modules).
        // High 6 bits of each u32 slot hold a hash tag to skip 63/64 collisions.
        let buckets=(n.next_power_of_two().clamp(128,1<<19))>>2;
        let mask=buckets-1;
        let mut lookup=vec![[u32::MAX;4];buckets];
        let mut var=u32::MAX;
        for i in 0..n {
            let cur=self.nodes[i];
            let node=cur.node;
            let id=i as u32;
            if node.tag==VAR && node.loose<64 {
                var=var.min(id);
                self.nodes[i].meta.shape=var;
                continue;
            }
            if node.loose==0 || node.loose>=64 || !matches!(node.tag,APP|LAM|PI|LET|PROJ) {
                self.nodes[i].meta.shape=id;
                continue;
            }
            let (x, y, z) = match node.tag {
                PROJ => (node.a, node.b, self.nodes[node.c as usize].meta.shape),
                LET => (
                    self.nodes[node.a as usize].meta.shape,
                    self.nodes[node.b as usize].meta.shape,
                    self.nodes[node.c as usize].meta.shape,
                ),
                _ => (
                    self.nodes[node.a as usize].meta.shape,
                    self.nodes[node.b as usize].meta.shape,
                    0,
                ),
            };
            let am=cur.meta.free;
            let h=x.wrapping_mul(0x9e3779b1)^y.wrapping_mul(0x85ebca77)^z.wrapping_mul(0xc2b2ae35)^(am.count_ones()<<4)^u32::from(node.tag);
            // 6-bit tag above 25-bit node id; cap at 0x7e so packed != u32::MAX.
            let tag=(h>>25)&0x7e;
            let packed=id|(tag<<25);
            let set=&mut lookup[(h as usize)&mask];
            let mut found=u32::MAX;
            let mut matched_way=0usize;
            for way in 0..4 {
                let entry=set[way];
                if entry==u32::MAX {break;}
                if (entry>>25)==tag {
                    let other=entry&((1<<25)-1);
                    let old_nm=self.nodes[other as usize];
                    let old=old_nm.node;
                    if old.tag==node.tag {
                        let matched = match node.tag {
                            PROJ => {
                                old.a==x && old.b==y && self.nodes[old.c as usize].meta.shape==z
                            }
                            LET => {
                                let bm=old_nm.meta.free;
                                if am!=bm && am.count_ones()!=bm.count_ones() { false } else {
                                let oa=self.nodes[old.a as usize].meta;
                                let ob=self.nodes[old.b as usize].meta;
                                let oc=self.nodes[old.c as usize].meta;
                                if oa.shape==x && ob.shape==y && oc.shape==z {
                                    let ca=self.nodes[node.a as usize].meta;
                                    let cb=self.nodes[node.b as usize].meta;
                                    let cc=self.nodes[node.c as usize].meta;
                                    if am==bm {
                                        ca.free==oa.free && cb.free==ob.free && (cc.free>>1)==(oc.free>>1) && (cc.free&1)==(oc.free&1)
                                    } else {
                                        (cc.free&1)==(oc.free&1)
                                            && ca.free.count_ones()==oa.free.count_ones()
                                            && cb.free.count_ones()==ob.free.count_ones()
                                            && (cc.free>>1).count_ones()==(oc.free>>1).count_ones()
                                            && ranks(ca.free,am)==ranks(oa.free,bm)
                                            && ranks(cb.free,am)==ranks(ob.free,bm)
                                            && ranks(cc.free>>1,am)==ranks(oc.free>>1,bm)
                                    }
                                } else { false }
                                }
                            }
                            _ => {
                                let bm=old_nm.meta.free;
                                if am!=bm && am.count_ones()!=bm.count_ones() { false } else {
                                let oa=self.nodes[old.a as usize].meta;
                                let ob=self.nodes[old.b as usize].meta;
                                if oa.shape==x && ob.shape==y {
                                    let ca=self.nodes[node.a as usize].meta;
                                    let cb=self.nodes[node.b as usize].meta;
                                    let a0=ca.free;
                                    let b0=oa.free;
                                    let a1=cb.free;
                                    let b1=ob.free;
                                    let bind=u64::from(node.tag!=APP);
                                    if am==bm {
                                        a0==b0 && (a1>>bind)==(b1>>bind)
                                    } else {
                                        a1&bind==b1&bind
                                            && a0.count_ones()==b0.count_ones()
                                            && (a1>>bind).count_ones()==(b1>>bind).count_ones()
                                            && ranks(a0,am)==ranks(b0,bm) && ranks(a1>>bind,am)==ranks(b1>>bind,bm)
                                    }
                                } else { false }
                                }
                            }
                        };
                        if matched {
                            found=other;
                            matched_way=way;
                            break;
                        }
                    }
                }
            }
            if found!=u32::MAX {
                if matched_way!=0 {set.swap(0,matched_way);}
                self.nodes[i].meta.shape=found;
                continue;
            }
            set[3]=set[2];
            set[2]=set[1];
            set[1]=set[0];
            set[0]=packed;
            self.nodes[i].meta.shape=id;
        }
    }
}

#[cfg(test)]
#[path = "shape_tests.rs"]
mod tests;
