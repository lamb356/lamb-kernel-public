//! Immutable representation. The two low-level inputs to an evaluation are
//! a node number and an environment number. No worker writes into this DAG.
use crate::{Checked, ErrorKind, Input};
use crate::ir::{ExprRef, LevelRef};
use crate::plan::{Entry, Plan, NON_PROP};
use crate::primitives::*;

pub(crate) const VAR: u8 = 0;
pub(crate) const SORT: u8 = 1;
pub(crate) const CONST: u8 = 2;
pub(crate) const APP: u8 = 3;
pub(crate) const LAM: u8 = 4;
pub(crate) const PI: u8 = 5;
pub(crate) const LET: u8 = 6;
pub(crate) const NAT: u8 = 7;
pub(crate) const STR: u8 = 8;
pub(crate) const PROJ: u8 = 9;
pub(crate) const BIG: u8 = 10;
pub(crate) const MAX_NODES: usize = 1 << 25;

pub(crate) const FLAG_LEVELS: u8 = 1;
pub(crate) const FLAG_MULTI: u8 = 2;

#[derive(Clone, Copy, Debug)]
#[repr(C, align(16))]
pub(crate) struct Node {
    pub tag: u8,
    pub flags: u8,
    pub loose: u16,
    pub a: u32,
    pub b: u32,
    pub c: u32,
}

const _: () = assert!(std::mem::size_of::<Node>() == 16);

#[derive(Clone, Copy, Debug, Default)]
#[repr(C, align(16))]
pub(crate) struct Meta {
    pub free: u64,
    pub shape: u32,
    pub charge: u32,
}

const _: () = assert!(std::mem::size_of::<Meta>() == 16);

#[derive(Clone, Copy, Debug)]
#[repr(C, align(32))]
pub(crate) struct NodeMeta {
    pub node: Node,
    pub meta: Meta,
}

const _: () = assert!(std::mem::size_of::<NodeMeta>() == 32);

impl Node {
    #[inline]
    pub fn new(tag:u8,a:u32,b:u32,c:u32) -> Self {
        Self {tag, flags:0, loose:0, a, b, c}
    }
    #[inline]
    pub fn levels(self) -> bool { self.flags & FLAG_LEVELS != 0 }
    #[inline]
    pub fn set_levels(&mut self, v:bool) {
        if v { self.flags |= FLAG_LEVELS; } else { self.flags &= !FLAG_LEVELS; }
    }
    #[inline]
    pub fn multi_ref(self) -> bool { self.flags & FLAG_MULTI != 0 }
}

#[derive(Default)]
pub(crate) struct Inductive {
    pub fields: u32,
    pub ctor: u32,
    pub params: u32,
    pub prop: bool,
    pub is_rec: bool,
    pub positive_sort: bool,
    pub observed_proof: bool,
    pub sort_level:u32,
}

#[derive(Default,Clone,Copy)]
pub(crate) struct Constructor {
    pub ind: u32,
    pub fields: u32,
    pub params: u32,
}

#[derive(Clone,Copy)]
pub(crate) struct Rule {
    pub ctor: u32,
    pub fields: u32,
    pub rhs: u32,
    pub body: u32,
}

pub(crate) struct Recursor {
    pub ind: u32,
    pub prefix: u32,
    pub major: u32,
    pub rules: Vec<Rule>,
    pub k_type: u32,
}

#[derive(Default)]
pub(crate) struct Builtins {
    pub nat: u32,
    pub string: u32,
    pub zero: u32,
    pub succ: u32,
    pub bool_true: u32,
    pub bool_false: u32,
    pub char_ty: u32,
    pub char_of_nat: u32,
    pub list_nil: u32,
    pub list_cons: u32,
    pub list_nil_0: u32,
    pub list_cons_0: u32,
    pub string_mk: u32,
    pub string_of_list: u32,
    pub string_is_mk: bool,
    pub nat_ops: [u32;8],
    pub quot: [u32;4],
}

#[derive(Clone,Copy,Debug)]
pub(crate) struct Task {
    pub id: u32,
    pub cost: u32,
}

#[derive(Clone,Copy)]
pub(crate) struct Group {
    pub first:usize,
    pub end:usize,
    pub cost:u32,
}

#[derive(Default)]
pub(crate) struct SharedEnv {
    pub entries: Vec<Entry>,
    pub cases: Vec<crate::cases::Cases>,
    pub nodes: Vec<NodeMeta>,
    pub live_done: usize,
    pub substitution_limit: u64,
    pub modes:Vec<u8>,
    pub prop_result:Vec<u64>,
    pub has_observed_proof:bool,
    pub has_unit_like:bool,
    pub compat_lean4:bool,
    pub params: Vec<u32>,
    pub levels: Vec<LevelView>,
    pub lists: Vec<u32>,
    pub strings: Vec<Box<str>>,
    pub ind: Vec<Inductive>,
    pub ctor: Vec<Constructor>,
    pub rec: Vec<Recursor>,
    pub builtins: Builtins,
    pub tasks: Vec<Task>,
    pub groups: Vec<Group>,
    pub axioms: Vec<u32>,
    pub sorry: bool,
}

// A max over all direct references is an exact certificate of backward
// dependencies in a totally ordered module. Bit i names one *distinct*
// universe parameter. Wider modules use the scalar checker.
// During compile(), latest (bits 0..20) and depth (bits 20..32) are parked
// in Node.shape, which shape.rs::templates() unconditionally overwrites.
const SCOPE_LATEST_MASK: u32 = (1 << 20) - 1;
const SCOPE_DEPTH_SHIFT: u32 = 20;

#[derive(Default,Clone,Copy)]
struct Scope {
    names: u32,
    weight: u32,
}

impl SharedEnv {
    #[inline]
    pub fn entry(&self, id:u32) -> Entry { self.entries[id as usize] }

    #[inline]
    pub fn node(&self, id:u32) -> Node { self.nodes[id as usize & (MAX_NODES-1)].node }

    #[inline]
    pub fn meta(&self, id:u32) -> Meta { self.nodes[id as usize & (MAX_NODES-1)].meta }

    #[inline]
    pub fn is_prop_result(&self, id:u32) -> bool {
        let i=id as usize;
        self.prop_result.get(i>>6).is_some_and(|&w|(w>>(i&63))&1!=0)
    }

    pub fn words(&self) -> usize {
        use std::mem::size_of_val;
        let bytes=size_of_val(self.cases.as_slice())+self.cases.iter().map(|c|size_of_val(c.branches.as_ref())).sum::<usize>()+size_of_val(self.entries.as_slice())+size_of_val(self.nodes.as_slice())
            +size_of_val(self.levels.as_slice())
            +size_of_val(self.ind.as_slice())+size_of_val(self.ctor.as_slice())
            +size_of_val(self.groups.as_slice())+size_of_val(self.rec.as_slice())+size_of_val(self.tasks.as_slice())
            +self.rec.iter().map(|r|size_of_val(r.rules.as_slice())).sum::<usize>()
            +size_of_val(self.strings.as_slice())+self.strings.iter().map(|s|s.len()).sum::<usize>();
        bytes.div_ceil(4)+self.modes.len().div_ceil(4)+self.prop_result.len()*2+self.params.len()+self.lists.len()+self.axioms.len()
    }

    pub fn literal(&mut self, natural:bool, s:&str) -> Node {
        if natural {
            if let Ok(v) = s.parse::<u32>() {return Node::new(NAT,v,0,0);}
        }
        let id = self.strings.len() as u32;
        self.strings.push(s.into());
        Node::new(if natural {BIG} else {STR},id,0,0)
    }

    /// Compute the number of outer substitutions observable from this node,
    /// its live-variable bitmask, and its substitution charge in one pass.
    /// Term and universe closures can be erased independently.
    #[inline]
    pub fn append(&mut self, mut n:Node) -> Checked<u32> {
        let id = self.nodes.len();
        if id >= MAX_NODES {return Err(ErrorKind::ArenaOom);}
        let mut m = Meta::default();
        match n.tag {
            VAR => {
                n.loose = u16::try_from(n.a).ok().and_then(|i|i.checked_add(1)).ok_or(ErrorKind::StackOverflow)?;
                m.free = if n.loose >= 64 {u64::MAX} else {1u64 << n.a};
            }
            APP => {
                let (a, ma) = (self.node(n.a), self.meta(n.a));
                let (b, mb) = (self.node(n.b), self.meta(n.b));
                n.loose = a.loose.max(b.loose);
                n.set_levels(a.levels() || b.levels());
                m.free = if n.loose >= 64 {u64::MAX} else {ma.free | mb.free};
                m.charge = if n.loose == 0 {0} else {1u32.saturating_add(ma.charge).saturating_add(mb.charge)};
            }
            LAM | PI => {
                let (a, ma) = (self.node(n.a), self.meta(n.a));
                let (b, mb) = (self.node(n.b), self.meta(n.b));
                n.loose = a.loose.max(b.loose.saturating_sub(1));
                n.set_levels(a.levels() || b.levels());
                m.free = if n.loose >= 64 {u64::MAX} else {ma.free | (mb.free >> 1)};
                m.charge = if n.loose == 0 {0} else {1u32.saturating_add(ma.charge).saturating_add(mb.charge)};
            }
            LET => {
                let (a, ma) = (self.node(n.a), self.meta(n.a));
                let (b, mb) = (self.node(n.b), self.meta(n.b));
                let (c, mc) = (self.node(n.c), self.meta(n.c));
                n.loose = a.loose.max(b.loose).max(c.loose.saturating_sub(1));
                n.set_levels(a.levels() || b.levels() || c.levels());
                m.free = if n.loose >= 64 {u64::MAX} else {ma.free | mb.free | (mc.free >> 1)};
                m.charge = if n.loose == 0 {0} else {1u32.saturating_add(ma.charge).saturating_add(mb.charge).saturating_add(mc.charge)};
            }
            PROJ => {
                let (s, ms) = (self.node(n.c), self.meta(n.c));
                n.loose = s.loose;
                n.set_levels(s.levels());
                m.free = if n.loose >= 64 {u64::MAX} else {ms.free};
                m.charge = if n.loose == 0 {0} else {1u32.saturating_add(ms.charge)};
            }
            _ => {}
        }
        self.nodes.push(NodeMeta { node: n, meta: m });
        if self.live_done == id {self.live_done = id + 1;}
        Ok(id as u32)
    }

    // The wire DAG is independent of scalar-generated terms. Recursor
    // and quotient arities are the only pending signature checks.
    // Returns (pending_arities, seen_bitset, multi_bitset) for mark_non_prop_with.
    pub fn compile(&mut self, view:&Input<'_>, plan:&Plan) -> Checked<(Vec<(u32,u32)>,Vec<u64>,Vec<u64>)> {
        let n_exprs = view.n_exprs() as usize;
        if n_exprs >= MAX_NODES {return Err(ErrorKind::ArenaOom);}
        if view.n_decls() >= SCOPE_LATEST_MASK {return Err(ErrorKind::Other);}
        let mut pending=Vec::new();
        let mut bits = vec![0u32;view.n_names() as usize];
        let mut next = 0;
        let mut levels = Vec::<u32>::with_capacity(view.n_levels() as usize);
        for i in 0..view.n_levels() {
            let mask = match view.level(i).ok_or(ErrorKind::MalformedIr)? {
                LevelRef::Zero => 0,
                LevelRef::Param(name) => {
                    if bits[name as usize]==0 {
                        bits[name as usize] = 1u32.checked_shl(next).ok_or(ErrorKind::Other)?;
                        next += 1;
                    }
                    bits[name as usize]
                }
                LevelRef::Succ(a) => levels[a as usize],
                LevelRef::Max(a,b) | LevelRef::IMax(a,b) => levels[a as usize] | levels[b as usize],
            };
            levels.push(mask);
        }
        let mut scopes = Vec::<Scope>::with_capacity(n_exprs);
        let words = n_exprs.div_ceil(64);
        let mut seen = vec![0u64; words];
        let mut multi = vec![0u64; words];
        let bounds:Vec<_>=plan.entries.iter().map(|e| {
            let row=if e.is_safe() {e.row.saturating_add(1)} else {SCOPE_LATEST_MASK};
            let arity=if matches!(e.kind(),CONST_REC|CONST_QUOT) {SENTINEL} else {e.arity()};
            (row,arity)
        }).collect();
        let mut literal_bytes=0usize;
        for i in 0..view.n_exprs() {
            let (node, mut meta, names, latest, depth, weight) = match view.expr(i).ok_or(ErrorKind::MalformedIr)? {
                ExprRef::BVar(j) => {
                    let loose = u16::try_from(j).ok().and_then(|v|v.checked_add(1)).ok_or(ErrorKind::StackOverflow)?;
                    let mut n = Node::new(VAR,j,0,0);
                    n.loose = loose;
                    let m = Meta {free: if loose >= 64 {u64::MAX} else {1u64 << j}, shape: 0, charge: 0};
                    (n, m, 0, 0, 1u32, 1u32)
                }
                ExprRef::Sort(l) => {
                    let names = levels[l as usize];
                    let mut n = Node::new(SORT,l,0,0);
                    if names != 0 {n.flags = FLAG_LEVELS;}
                    (n, Meta::default(), names, 0, 1, 1)
                }
                ExprRef::Const{name,levels_start,levels_len} => {
                    let id = plan.by_name[name as usize];
                    let (row,arity) = bounds[id as usize];
                    let latest = if arity==levels_len {row}
                        else if arity==SENTINEL {pending.push((id,levels_len)); row}
                        else {SCOPE_LATEST_MASK};
                    let mut names = 0;
                    for &l in &self.lists[levels_start as usize..(levels_start+levels_len) as usize] {
                        names |= levels[l as usize];
                    }
                    let mut n = Node::new(CONST,id,levels_start,levels_len);
                    if names != 0 {n.flags = FLAG_LEVELS;}
                    (n, Meta::default(), names, latest, 1, 1)
                }
                ExprRef::App{fn_expr,arg_expr} => {
                    let (a, ma) = (self.node(fn_expr), self.meta(fn_expr));
                    let (b, mb) = (self.node(arg_expr), self.meta(arg_expr));
                    let (sa, sb) = (scopes[fn_expr as usize], scopes[arg_expr as usize]);
                    let w0 = (fn_expr as usize) >> 6;
                    let bit0 = 1u64 << (fn_expr & 63);
                    multi[w0] |= seen[w0] & bit0;
                    seen[w0] |= bit0;
                    let w1 = (arg_expr as usize) >> 6;
                    let bit1 = 1u64 << (arg_expr & 63);
                    multi[w1] |= seen[w1] & bit1;
                    seen[w1] |= bit1;
                    let loose = a.loose.max(b.loose);
                    let names = sa.names | sb.names;
                    let n = Node {
                        tag: APP,
                        flags: if names != 0 {FLAG_LEVELS} else {0},
                        loose,
                        a: fn_expr, b: arg_expr, c: 0,
                    };
                    let m = Meta {
                        free: if loose >= 64 {u64::MAX} else {ma.free | mb.free},
                        shape: 0,
                        charge: if loose == 0 {0} else {1u32.saturating_add(ma.charge).saturating_add(mb.charge)},
                    };
                    let latest = (ma.shape & SCOPE_LATEST_MASK).max(mb.shape & SCOPE_LATEST_MASK);
                    let depth = (ma.shape >> SCOPE_DEPTH_SHIFT).max(mb.shape >> SCOPE_DEPTH_SHIFT) + 1;
                    let weight = sa.weight.saturating_add(sb.weight).saturating_add(1);
                    (n, m, names, latest, depth, weight)
                }
                ExprRef::Lam{ty,body,..} => {
                    let (a, ma) = (self.node(ty), self.meta(ty));
                    let (b, mb) = (self.node(body), self.meta(body));
                    let (sa, sb) = (scopes[ty as usize], scopes[body as usize]);
                    let w0 = (ty as usize) >> 6;
                    let bit0 = 1u64 << (ty & 63);
                    multi[w0] |= seen[w0] & bit0;
                    seen[w0] |= bit0;
                    let w1 = (body as usize) >> 6;
                    let bit1 = 1u64 << (body & 63);
                    multi[w1] |= seen[w1] & bit1;
                    seen[w1] |= bit1;
                    let loose = a.loose.max(b.loose.saturating_sub(1));
                    let names = sa.names | sb.names;
                    let n = Node {
                        tag: LAM,
                        flags: if names != 0 {FLAG_LEVELS} else {0},
                        loose,
                        a: ty, b: body, c: 0,
                    };
                    let m = Meta {
                        free: if loose >= 64 {u64::MAX} else {ma.free | (mb.free >> 1)},
                        shape: 0,
                        charge: if loose == 0 {0} else {1u32.saturating_add(ma.charge).saturating_add(mb.charge)},
                    };
                    let latest = (ma.shape & SCOPE_LATEST_MASK).max(mb.shape & SCOPE_LATEST_MASK);
                    let depth = (ma.shape >> SCOPE_DEPTH_SHIFT).max(mb.shape >> SCOPE_DEPTH_SHIFT) + 1;
                    let weight = sa.weight.saturating_add(sb.weight).saturating_add(1);
                    (n, m, names, latest, depth, weight)
                }
                ExprRef::Forall{ty,body,..} => {
                    let (a, ma) = (self.node(ty), self.meta(ty));
                    let (b, mb) = (self.node(body), self.meta(body));
                    let (sa, sb) = (scopes[ty as usize], scopes[body as usize]);
                    let w0 = (ty as usize) >> 6;
                    let bit0 = 1u64 << (ty & 63);
                    multi[w0] |= seen[w0] & bit0;
                    seen[w0] |= bit0;
                    let w1 = (body as usize) >> 6;
                    let bit1 = 1u64 << (body & 63);
                    multi[w1] |= seen[w1] & bit1;
                    seen[w1] |= bit1;
                    let loose = a.loose.max(b.loose.saturating_sub(1));
                    let names = sa.names | sb.names;
                    let n = Node {
                        tag: PI,
                        flags: if names != 0 {FLAG_LEVELS} else {0},
                        loose,
                        a: ty, b: body, c: 0,
                    };
                    let m = Meta {
                        free: if loose >= 64 {u64::MAX} else {ma.free | (mb.free >> 1)},
                        shape: 0,
                        charge: if loose == 0 {0} else {1u32.saturating_add(ma.charge).saturating_add(mb.charge)},
                    };
                    let latest = (ma.shape & SCOPE_LATEST_MASK).max(mb.shape & SCOPE_LATEST_MASK);
                    let depth = (ma.shape >> SCOPE_DEPTH_SHIFT).max(mb.shape >> SCOPE_DEPTH_SHIFT) + 1;
                    let weight = sa.weight.saturating_add(sb.weight).saturating_add(1);
                    (n, m, names, latest, depth, weight)
                }
                ExprRef::Let{ty,val,body,..} => {
                    let (a, ma) = (self.node(ty), self.meta(ty));
                    let (b, mb) = (self.node(val), self.meta(val));
                    let (c, mc) = (self.node(body), self.meta(body));
                    let (sa, sb, sc) = (scopes[ty as usize], scopes[val as usize], scopes[body as usize]);
                    for idx in [ty, val, body] {
                        let w = (idx as usize) >> 6;
                        let bit = 1u64 << (idx & 63);
                        multi[w] |= seen[w] & bit;
                        seen[w] |= bit;
                    }
                    let loose = a.loose.max(b.loose).max(c.loose.saturating_sub(1));
                    let names = sa.names | sb.names | sc.names;
                    let n = Node {
                        tag: LET,
                        flags: if names != 0 {FLAG_LEVELS} else {0},
                        loose,
                        a: ty, b: val, c: body,
                    };
                    let m = Meta {
                        free: if loose >= 64 {u64::MAX} else {ma.free | mb.free | (mc.free >> 1)},
                        shape: 0,
                        charge: if loose == 0 {0} else {1u32.saturating_add(ma.charge).saturating_add(mb.charge).saturating_add(mc.charge)},
                    };
                    let latest = (ma.shape & SCOPE_LATEST_MASK).max(mb.shape & SCOPE_LATEST_MASK).max(mc.shape & SCOPE_LATEST_MASK);
                    let depth = (ma.shape >> SCOPE_DEPTH_SHIFT).max(mb.shape >> SCOPE_DEPTH_SHIFT).max(mc.shape >> SCOPE_DEPTH_SHIFT) + 1;
                    let weight = sa.weight.saturating_add(sb.weight).saturating_add(sc.weight).saturating_add(1);
                    (n, m, names, latest, depth, weight)
                }
                ExprRef::Proj{type_name,field_idx,struct_expr} => {
                    let id = plan.by_name[type_name as usize];
                    let (c, mc) = (self.node(struct_expr), self.meta(struct_expr));
                    let sc = scopes[struct_expr as usize];
                    let w = (struct_expr as usize) >> 6;
                    let bit = 1u64 << (struct_expr & 63);
                    multi[w] |= seen[w] & bit;
                    seen[w] |= bit;
                    let names = sc.names;
                    let n = Node {
                        tag: PROJ,
                        flags: if names != 0 {FLAG_LEVELS} else {0},
                        loose: c.loose,
                        a: id, b: field_idx, c: struct_expr,
                    };
                    let m = Meta {
                        free: if c.loose >= 64 {u64::MAX} else {mc.free},
                        shape: 0,
                        charge: if c.loose == 0 {0} else {1u32.saturating_add(mc.charge)},
                    };
                    let latest = bounds[id as usize].0.max(mc.shape & SCOPE_LATEST_MASK);
                    let depth = (mc.shape >> SCOPE_DEPTH_SHIFT) + 1;
                    let weight = sc.weight.saturating_add(1);
                    (n, m, names, latest, depth, weight)
                }
                ExprRef::LitNat(v) => {
                    literal_bytes+=v.len();
                    if literal_bytes>4<<20 {return Err(ErrorKind::ArenaOom);}
                    let (row,arity) = bounds[plan.nat as usize];
                    let latest = if arity==0 { row } else { SCOPE_LATEST_MASK };
                    (self.literal(true,v), Meta::default(), 0, latest, 1, 1)
                }
                ExprRef::LitStr(v) => {
                    literal_bytes+=v.len();
                    if literal_bytes>4<<20 {return Err(ErrorKind::ArenaOom);}
                    let (row,arity) = bounds[plan.string as usize];
                    let latest = if arity==0 { row } else { SCOPE_LATEST_MASK };
                    (self.literal(false,v), Meta::default(), 0, latest, 1, 1)
                }
            };
            // A tail check can traverse binders without native frames or
            // locals. Very deep syntax still has to respect the scalar
            // context and stack limits, including erased let binders.
            if depth>1024 {return Err(ErrorKind::StackOverflow);}
            meta.shape = latest | (depth << SCOPE_DEPTH_SHIFT);
            self.nodes.push(NodeMeta { node, meta });
            scopes.push(Scope {names, weight});
        }
        self.live_done = self.nodes.len();
        for (i,&entry) in plan.entries.iter().enumerate().skip(1) {
            if plan.scalar[entry.row as usize] {continue;}
            let mut names = 0;
            let start = entry.params as usize;
            let end = start + entry.arity() as usize;
            for (off,&name) in self.params[start..end].iter().enumerate() {
                if self.params[start..start+off].contains(&name) {
                    return Err(ErrorKind::DuplicateLevelParam);
                }
                names |= bits[name as usize];
            }
            let mut work = 0u32;
            for root in [entry.ty,entry.value] {
                if root == SENTINEL {continue;}
                let s = scopes[root as usize];
                let latest = self.nodes[root as usize].meta.shape & SCOPE_LATEST_MASK;
                if latest > entry.row || s.names & !names != 0 || self.node(root).loose != 0 {
                    return Err(ErrorKind::UnknownConstant);
                }
                work = work.saturating_add(s.weight);
            }
            self.tasks.push(Task {id:i as u32,cost:work});
        }
        Ok((pending, seen, multi))
    }

    pub fn group_tasks(&mut self) {
        // Work units have deterministic boundaries, independent of pool
        // width. A unit visits consecutive non-special rows in order. A
        // scalar row or a newly visible primitive always starts a new unit.
        let b=&self.builtins;
        let mut primitive_rows=Vec::new();
        for id in [b.nat,b.string,b.zero,b.succ,b.bool_true,b.bool_false].into_iter()
                   .chain(b.nat_ops).chain(b.quot) {
            if id!=0 {primitive_rows.push(self.entry(id).row);}
        }
        let limit=(self.tasks.iter().map(|t|u64::from(t.cost)).sum::<u64>()/48).clamp(512,32768) as u32;
        let mut first=0;
        while first<self.tasks.len() {
            let mut end=first+1;
            let mut cost=self.tasks[first].cost;
            while end<self.tasks.len() && end-first<64 {
                let prev=self.entry(self.tasks[end-1].id).row;
                let t=self.tasks[end];
                if cost.saturating_add(t.cost)>limit || self.entry(t.id).row!=prev+1 || primitive_rows.contains(&prev) {break;}
                cost+=t.cost;
                end+=1;
            }
            self.groups.push(Group{first,end,cost});
            first=end;
        }
        self.groups.sort_unstable_by_key(|g|std::cmp::Reverse(g.cost));
    }

    pub fn live_variables(&mut self) {
        let start=self.live_done;
        let len=self.nodes.len();
        for i in start..len {
            let n=self.nodes[i].node;
            let open=if n.loose==0 || n.tag==VAR {0} else {
                let mut count=1u32;
                if matches!(n.tag,APP|PI|LAM|LET) {
                    count=count.saturating_add(self.nodes[n.a as usize].meta.charge)
                        .saturating_add(self.nodes[n.b as usize].meta.charge);
                }
                if matches!(n.tag,PROJ|LET) {
                    count=count.saturating_add(self.nodes[n.c as usize].meta.charge);
                }
                count
            };
            // Saturate outside a word. A parent with 64 live positions
            // must still conservatively include the top bit after a shift.
            let mask=if n.loose>=64 {u64::MAX} else {
                match n.tag {
                    VAR => 1<<n.a,
                    APP => self.nodes[n.a as usize].meta.free | self.nodes[n.b as usize].meta.free,
                    LAM | PI => self.nodes[n.a as usize].meta.free | (self.nodes[n.b as usize].meta.free>>1),
                    LET => self.nodes[n.a as usize].meta.free | self.nodes[n.b as usize].meta.free | (self.nodes[n.c as usize].meta.free>>1),
                    PROJ => self.nodes[n.c as usize].meta.free,
                    _ => 0,
                }
            };
            self.nodes[i].meta.free=mask;
            self.nodes[i].meta.charge=open;
        }
        self.live_done=len;
    }
    #[cfg(test)]
    pub fn mark_non_prop(&mut self) {
        self.mark_non_prop_with(Vec::new(), Vec::new(), 0);
    }

    pub fn mark_non_prop_with(&mut self, mut seen: Vec<u64>, mut multi: Vec<u64>, scanned: usize) {
        // Track seen & multi_ref in L2-resident bitsets. Wire nodes [..scanned]
        // were already counted during compile(); only scan appended nodes and roots.
        let len=self.nodes.len();
        let words=len.div_ceil(64);
        seen.resize(words,0);
        multi.resize(words,0);
        let mut mark=|id:u32| {
            let idx=id as usize;
            if idx<len {
                let w=idx>>6;
                let bit=1u64<<(idx&63);
                multi[w]|=seen[w]&bit;
                seen[w]|=bit;
            }
        };
        for nm in &self.nodes[scanned..] {
            let n = nm.node;
            match n.tag {
                APP|PI|LAM => { mark(n.a); mark(n.b); }
                LET => { mark(n.a); mark(n.b); mark(n.c); }
                PROJ => mark(n.c),
                _ => {}
            }
        }
        for e in &self.entries[1..] {
            if e.ty!=SENTINEL { mark(e.ty); }
            if e.value!=SENTINEL && matches!(e.kind(),CONST_DEF|CONST_THM|CONST_OPAQUE) {
                mark(e.value);
            }
        }
        for r in &self.rec {
            if r.k_type!=SENTINEL { mark(r.k_type); }
            for rule in &r.rules {
                mark(rule.rhs);
            }
        }
        for (w,&bits) in multi.iter().enumerate() {
            let mut m=bits;
            while m!=0 {
                let b=m.trailing_zeros() as usize;
                self.nodes[(w<<6)+b].node.flags|=FLAG_MULTI;
                m&=m-1;
            }
        }
        let b=&self.builtins;
        // A constant can head a redex in neither mode, only with delta,
        // or even when only primitive and recursor reductions are enabled.
        self.modes=self.entries.iter().enumerate().map(|(i,e)|{
            let id=i as u32;
            if e.kind()==CONST_REC || b.nat_ops.contains(&id) || id==b.succ || id==b.quot[2] {2}
            else if e.kind()==CONST_DEF {1}
            else {0}
        }).collect();
        self.has_observed_proof = self.ind.iter().any(|m| m.observed_proof);
        self.has_unit_like = self.ind.iter().any(|m| !m.prop && !m.is_rec && m.ctor != 0 && m.fields == 0);
        self.prop_result = vec![0u64; self.entries.len().div_ceil(64)];
        for i in 1..self.entries.len() {
            let entry = self.entries[i];
            let mut t = self.node(entry.ty);
            while t.tag == PI { t = self.node(t.b); }
            let (non_prop, mut prop_res) = if t.tag == SORT {
                (true, false)
            } else {
                while t.tag == APP {t = self.node(t.a);}
                if t.tag == CONST {
                    let head = self.entry(t.a);
                    if head.kind()==CONST_INDUCT {
                        let im=&self.ind[head.value as usize];
                        (im.positive_sort, im.prop)
                    } else {(false, false)}
                } else {(false, false)}
            };
            if entry.kind()==CONST_THM { prop_res = true; }
            if non_prop {self.entries[i].flags |= NON_PROP;}
            if prop_res {self.prop_result[i>>6] |= 1u64<<(i&63);}
        }
    }
}
