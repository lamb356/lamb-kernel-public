//! Retain the scalar inductive, quotient and mutual-definition algorithms.
//! They operate on a closed subsequence, with the original IR indices. Copy
//! only the kernel-generated recursor types and rules into the shared DAG.
use crate::env::*;
use crate::plan::{Plan, ARITY_SHIFT};
use crate::primitives::*;
use crate::ir::{IrView, LevelRef, NameRef};
use crate::vm::KernelState;
use crate::{Checked, CheckConfig, CheckOutcome, ErrorKind, Input};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct NameNode {
    pub parent: u32,
    pub off: u32,
    pub val: u32,
    pub hi: u32,
    pub tag: u8,
}

pub(crate) struct DedupMeta {
    pub compat_lean4: bool,
    pub names: Vec<NameNode>,
    pub name_bytes: Vec<u8>,
    pub entry_name: Vec<u32>,
    pub params_name: Vec<u32>,
    pub level_param_name: Vec<u32>,
    pub n_decls: u32,
}

impl DedupMeta {
    fn from_view(view: &Input<'_>, compat_lean4: bool) -> Checked<Self> {
        let n = view.n_names() as usize;
        let mut names = Vec::with_capacity(n + 64);
        let mut name_bytes = Vec::with_capacity(n.saturating_mul(8));
        for i in 0..view.n_names() {
            let node = match view.name(i).ok_or(ErrorKind::MalformedIr)? {
                NameRef::Anon => NameNode { parent: 0, off: 0, val: 0, hi: 0, tag: 0 },
                NameRef::Str { parent, seg } => {
                    let off = u32::try_from(name_bytes.len()).map_err(|_| ErrorKind::ArenaOom)?;
                    let len = u32::try_from(seg.len()).map_err(|_| ErrorKind::ArenaOom)?;
                    name_bytes.extend_from_slice(seg.as_bytes());
                    NameNode { parent, off, val: len, hi: 0, tag: 1 }
                }
                NameRef::Num { parent, num } => NameNode {
                    parent,
                    off: 0,
                    val: num as u32,
                    hi: (num >> 32) as u32,
                    tag: 2,
                },
            };
            names.push(node);
        }
        let params_name = view.name_list_iter(0, view.n_name_lists()).collect();
        let mut level_param_name = Vec::with_capacity(view.n_levels() as usize);
        for i in 0..view.n_levels() {
            let p = match view.level(i).ok_or(ErrorKind::MalformedIr)? {
                LevelRef::Param(nm) => nm,
                _ => SENTINEL,
            };
            level_param_name.push(p);
        }
        Ok(Self {
            compat_lean4,
            names,
            name_bytes,
            entry_name: Vec::new(),
            params_name,
            level_param_name,
            n_decls: view.n_decls(),
        })
    }

    fn intern_ks_name(
        &mut self,
        ks: &KernelState<'_>,
        nm: u32,
        map: &mut KsNameMap<'_>,
        depth: u16,
    ) -> Checked<u32> {
        if let Some(id) = map.get(nm) {
            return Ok(id);
        }
        if depth >= 256 {
            return Err(ErrorKind::StackOverflow);
        }
        let node = match ks.pool.name_view(&ks.arena, nm)? {
            NameView::Anon => NameNode { parent: 0, off: 0, val: 0, hi: 0, tag: 0 },
            NameView::Str { parent, str_id } => {
                let p = self.intern_ks_name(ks, parent, map, depth + 1)?;
                let len = ks.pool.str_len(&ks.arena, str_id)?;
                let off = u32::try_from(self.name_bytes.len()).map_err(|_| ErrorKind::ArenaOom)?;
                self.name_bytes.reserve(len as usize);
                for i in 0..len {
                    self.name_bytes.push(ks.pool.str_byte_at(&ks.arena, str_id, i)?);
                }
                NameNode { parent: p, off, val: len, hi: 0, tag: 1 }
            }
            NameView::Num { parent, num } => {
                let p = self.intern_ks_name(ks, parent, map, depth + 1)?;
                NameNode {
                    parent: p,
                    off: 0,
                    val: num as u32,
                    hi: (num >> 32) as u32,
                    tag: 2,
                }
            }
        };
        if node.tag == 0 {
            map.insert(nm, 0);
            return Ok(0);
        }
        let id = u32::try_from(self.names.len()).map_err(|_| ErrorKind::ArenaOom)?;
        self.names.push(node);
        map.insert(nm, id);
        Ok(id)
    }

    #[inline]
    pub(crate) fn seg(&self, n: NameNode) -> &[u8] {
        let start = n.off as usize;
        &self.name_bytes[start..start + n.val as usize]
    }
}

// Compact open-addressed u32 -> u32 map avoiding SipHash in Import/lowering.
// SENTINEL is never a valid key.
struct RawMap {
    slots: Vec<(u32, u32)>,
    len: usize,
    mask: usize,
}

impl RawMap {
    fn with_capacity(cap: usize) -> Self {
        let size = cap.saturating_mul(2).next_power_of_two().max(16);
        Self { slots: vec![(SENTINEL, 0); size], len: 0, mask: size - 1 }
    }

    #[inline]
    fn get(&self, key: u32) -> Option<u32> {
        let mut idx = (key.wrapping_mul(0x9e37_79b1) as usize) & self.mask;
        loop {
            let (k, v) = self.slots[idx];
            if k == key { return Some(v); }
            if k == SENTINEL { return None; }
            idx = (idx + 1) & self.mask;
        }
    }

    #[inline]
    fn insert(&mut self, key: u32, val: u32) -> Option<u32> {
        if self.len * 2 >= self.slots.len() { self.grow(); }
        let mut idx = (key.wrapping_mul(0x9e37_79b1) as usize) & self.mask;
        loop {
            let (k, v) = self.slots[idx];
            if k == SENTINEL {
                self.slots[idx] = (key, val);
                self.len += 1;
                return None;
            }
            if k == key {
                self.slots[idx].1 = val;
                return Some(v);
            }
            idx = (idx + 1) & self.mask;
        }
    }

    #[cold]
    fn grow(&mut self) {
        let size = self.slots.len() * 2;
        let mask = size - 1;
        let mut slots = vec![(SENTINEL, 0); size];
        for &(k, v) in &self.slots {
            if k == SENTINEL { continue; }
            let mut idx = (k.wrapping_mul(0x9e37_79b1) as usize) & mask;
            while slots[idx].0 != SENTINEL { idx = (idx + 1) & mask; }
            slots[idx] = (k, v);
        }
        self.slots = slots;
        self.mask = mask;
    }
}

struct KsNameMap<'a> {
    nmap: &'a [u32],
    preloaded: u32,
    old: &'a [(u32, u32)],
    extra: RawMap,
}

impl<'a> KsNameMap<'a> {
    fn new(nmap: &'a [u32], preloaded: u32, old: &'a [(u32, u32)]) -> Self {
        Self {
            nmap,
            preloaded,
            old,
            extra: RawMap::with_capacity(64),
        }
    }

    #[inline]
    fn get(&self, key: u32) -> Option<u32> {
        if key < self.preloaded {
            if let Some(&(_, raw_idx)) = self.old.iter().find(|&&(k, _)| k == key) {
                return Some(raw_idx);
            }
            return self.extra.get(key);
        }
        let mut lo = 0usize;
        let mut hi = self.nmap.len();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let mut m = mid;
            while m < hi && self.nmap[m] < self.preloaded {
                m += 1;
            }
            if m == hi {
                hi = mid;
                continue;
            }
            match self.nmap[m].cmp(&key) {
                std::cmp::Ordering::Equal => return Some(m as u32),
                std::cmp::Ordering::Less => lo = m + 1,
                std::cmp::Ordering::Greater => hi = mid,
            }
        }
        self.extra.get(key)
    }

    #[inline]
    fn insert(&mut self, key: u32, val: u32) {
        self.extra.insert(key, val);
    }
}

struct Import<'a,'b> {
    ks: &'a KernelState<'b>,
    names: RawMap,
    exprs: RawMap,
    levels: RawMap,
    dedup: Option<&'a mut DedupMeta>,
    ks_names: KsNameMap<'a>,
}

impl Import<'_, '_> {
    fn name(&self, nm:u32) -> Checked<u32> {
        self.names.get(nm).ok_or(ErrorKind::UnknownConstant)
    }

    fn level(&mut self, env:&mut SharedEnv, raw:u32, depth:u16) -> Checked<u32> {
        if let Some(id) = self.levels.get(raw) {return Ok(id);}
        if depth>=192 {return Err(ErrorKind::StackOverflow);}
        let l = match self.ks.levels.view(&self.ks.arena,raw)? {
            LevelView::Succ(a) => LevelView::Succ(self.level(env,a,depth+1)?),
            LevelView::Max(a,b) => LevelView::Max(self.level(env,a,depth+1)?,self.level(env,b,depth+1)?),
            LevelView::IMax(a,b) => LevelView::IMax(self.level(env,a,depth+1)?,self.level(env,b,depth+1)?),
            l => l
        };
        let param_nm = match l {
            LevelView::Param(nm) => {
                if let Some(d) = self.dedup.as_deref_mut() {
                    d.intern_ks_name(self.ks, nm, &mut self.ks_names, 0)?
                } else {
                    SENTINEL
                }
            }
            _ => SENTINEL,
        };
        let id = env.levels.len() as u32;
        env.levels.push(l);
        if let Some(d) = self.dedup.as_deref_mut() {
            d.level_param_name.push(param_nm);
        }
        self.levels.insert(raw,id);
        Ok(id)
    }

    fn expr(&mut self, env:&mut SharedEnv, raw:u32, depth:u16) -> Checked<u32> {
        if let Some(id) = self.exprs.get(raw) {return Ok(id);}
        if depth>=192 {return Err(ErrorKind::StackOverflow);}
        let ks = self.ks;
        let mut node = match ks.exprs.view(&ks.arena,raw)? {
            ExprView::BVar(i) => Node::new(VAR,i,0,0),
            ExprView::FVar(_) => return Err(ErrorKind::Other),
            ExprView::Sort(l) => Node::new(SORT,self.level(env,l,0)?,0,0),
            ExprView::Const{name,ls_off,ls_len} => {
                let slot = self.name(name)?;
                let start = env.lists.len() as u32;
                for &l in ks.arena.slice(ls_off,ls_len)? {
                    let v = self.level(env,l,0)?;
                    env.lists.push(v);
                }
                Node::new(CONST,slot,start,ls_len)
            }
            ExprView::App{fn_id,arg_id} => Node::new(APP,self.expr(env,fn_id,depth+1)?,self.expr(env,arg_id,depth+1)?,0),
            ExprView::Lam{ty,body,..} => Node::new(LAM,self.expr(env,ty,depth+1)?,self.expr(env,body,depth+1)?,0),
            ExprView::Forall{ty,body,..} => Node::new(PI,self.expr(env,ty,depth+1)?,self.expr(env,body,depth+1)?,0),
            ExprView::Let{ty,val,body,..} => Node::new(LET,self.expr(env,ty,depth+1)?,self.expr(env,val,depth+1)?,self.expr(env,body,depth+1)?),
            ExprView::Proj{sname,idx,s} => Node::new(PROJ,self.name(sname)?,idx,self.expr(env,s,depth+1)?),
            lit @ (ExprView::LitStr(sid)|ExprView::LitNat(sid)) => {
                let len = ks.pool.str_len(&ks.arena,sid)?;
                let bytes = (0..len).map(|i|ks.pool.str_byte_at(&ks.arena,sid,i)).collect::<Checked<Vec<_>>>()?;
                env.literal(matches!(lit,ExprView::LitNat(_)),std::str::from_utf8(&bytes).map_err(|_|ErrorKind::Other)?)
            }
        };
        node.set_levels(ks.exprs.has_lparam(&ks.arena,raw)?);
        let id = env.append(node)?;
        self.exprs.insert(raw,id);
        Ok(id)
    }

    fn hydrate(&mut self, env:&mut SharedEnv, id:usize, header:ConstHeader) -> Checked<()> {
        let ks = self.ks;
        let mut entry = env.entries[id];
        let off=header.entry_off;
        if matches!(entry.kind(), CONST_QUOT|CONST_REC) {
            entry.params = env.params.len() as u32;
            let slice = ks.arena.slice(header.lparams_off,header.lparams_len)?;
            env.params.extend_from_slice(slice);
            if let Some(d) = self.dedup.as_deref_mut() {
                for &nm in slice {
                    let id = d.intern_ks_name(ks, nm, &mut self.ks_names, 0)?;
                    d.params_name.push(id);
                }
            }
            entry.ty = self.expr(env,header.ty,0)?;
            if env.node(entry.ty).loose != 0 {return Err(ErrorKind::Other);}
        }
        match entry.kind() {
            CONST_INDUCT => {
                let data = ks.env.read_induct(&ks.arena,off)?;
                let mut meta = Inductive {
                    fields:0, ctor:0, params:data.num_params, prop:data.is_prop, is_rec:data.is_rec, observed_proof:false,
                    positive_sort:ks.levels.is_not_zero(&ks.arena,data.sort_level)?,
                    sort_level:self.level(env,data.sort_level,0)?
                };
                if data.all_names_len==1 && data.num_indices==0 && data.ctors_len==1 {
                    let cn = ks.arena.get(data.ctors_off)?;
                    meta.ctor = self.name(cn)?;
                    let co = ks.env.lookup(&ks.arena,cn)?.ok_or(ErrorKind::InvalidInduct)?;
                    meta.fields = ks.env.read_ctor(&ks.arena,co)?.num_fields;
                }
                entry.value = env.ind.len() as u32;
                env.ind.push(meta);
            }
            CONST_CTOR => {
                let data = ks.env.read_ctor(&ks.arena,off)?;
                entry.value = env.ctor.len() as u32;
                env.ctor.push(Constructor {ind:self.name(data.ind_name)?,fields:data.num_fields,params:data.num_params});
            }
            CONST_REC => {
                let data = ks.env.read_rec(&ks.arena,off)?;
                let mut rules = Vec::with_capacity(data.rules_len as usize);
                for j in 0..data.rules_len {
                    let r = ks.env.read_rec_rule(&ks.arena,data.rules_off,j)?;
                    let rhs=self.expr(env,r.rhs,0)?;
                    if env.node(rhs).loose!=0 {return Err(ErrorKind::InvalidInduct);}
                    rules.push(Rule { ctor:self.name(r.ctor_name)?, fields:r.num_fields, rhs,body:SENTINEL });
                }
                let k_type = if data.is_k_target && data.k_ctor_ret_ty!=SENTINEL {
                    self.expr(env,data.k_ctor_ret_ty,0)?
                } else {SENTINEL};
                if k_type!=SENTINEL && env.node(k_type).loose!=0 {return Err(ErrorKind::InvalidInduct);}
                let prefix = data.num_params+data.num_motives+data.num_minors;
                entry.value = env.rec.len() as u32;
                env.rec.push(Recursor {ind:self.name(data.ind_name)?,prefix,major:prefix+data.num_indices,rules,k_type});
            }
            CONST_QUOT if entry.value != (header.flags>>8)&3 => return Err(ErrorKind::InvalidQuot),
            _ => {}
        }
        env.entries[id] = entry;
        Ok(())
    }
}

struct Graph {
    env: SharedEnv,
    arities: Vec<(u32,u32)>,
    seen: Vec<u64>,
    multi: Vec<u64>,
    scanned: usize,
}

fn graph(view:&Input<'_>,plan:&Plan)->Checked<Graph> {
    let scanned=view.n_exprs() as usize;
    let mut env=SharedEnv {
        nodes:Vec::with_capacity(scanned + plan.recursors.len()*128 + 256),
        lists:view.level_list_iter(0,view.n_level_lists()).collect(),
        params:view.name_list_iter(0,view.n_name_lists()).collect(),
        ..SharedEnv::default()
    };
    let (arities,seen,multi)=env.compile(view,plan)?;
    Ok(Graph{env,arities,seen,multi,scanned})
}

const ARENA_CACHE_CAP: usize = 4 << 20;

#[derive(Default)]
struct CachedArena {
    buf: Vec<u32>,
    dirty_cap: usize,
    dirty_peak: usize,
}

std::thread_local! {
    static ARENA_CACHE: std::cell::RefCell<CachedArena> = const {
        std::cell::RefCell::new(CachedArena { buf: Vec::new(), dirty_cap: 0, dirty_peak: 0 })
    };
}

struct ArenaGuard {
    buf: Vec<u32>,
    dirty_cap: usize,
    dirty_peak: usize,
}

impl ArenaGuard {
    #[inline]
    fn clear_dirty(&mut self) {
        let len = self.buf.len();
        let dc = self.dirty_cap.min(len);
        let dp = self.dirty_peak.min(dc);
        if dp == 0 {
            return;
        }
        if dp.saturating_mul(2) >= dc {
            self.buf[..dc].fill(0);
        } else {
            self.buf[..dp].fill(0);
            self.buf[dc - dp..dc].fill(0);
        }
        self.dirty_cap = 0;
        self.dirty_peak = 0;
    }

    fn take(cap: usize) -> Self {
        let cached = ARENA_CACHE.with(|c| std::mem::take(&mut *c.borrow_mut()));
        let mut g = Self {
            buf: cached.buf,
            dirty_cap: cached.dirty_cap,
            dirty_peak: cached.dirty_peak,
        };
        if g.buf.is_empty() {
            // Fresh vec![0; cap] uses OS zero pages via calloc rather than eager memset.
            g.buf = vec![0; cap];
            g.dirty_cap = 0;
            g.dirty_peak = 0;
        } else {
            g.clear_dirty();
            if g.buf.len() < cap {
                g.buf.resize(cap, 0);
            }
        }
        g.dirty_cap = cap;
        g.dirty_peak = cap;
        g
    }

    fn grow(&mut self, cap: usize) {
        self.clear_dirty();
        if self.buf.len() < cap {
            self.buf.resize(cap, 0);
        }
        self.dirty_cap = cap;
        self.dirty_peak = cap;
    }

    #[inline]
    fn record_usage(&mut self, cap: usize, peak: u32) {
        self.dirty_cap = cap;
        self.dirty_peak = (peak as usize).min(cap);
    }
}

impl Drop for ArenaGuard {
    fn drop(&mut self) {
        if self.buf.capacity() <= ARENA_CACHE_CAP {
            let mut next = CachedArena {
                buf: std::mem::take(&mut self.buf),
                dirty_cap: self.dirty_cap,
                dirty_peak: self.dirty_peak,
            };
            ARENA_CACHE.with(|c| {
                let mut slot = c.borrow_mut();
                if next.buf.capacity() >= slot.buf.capacity() {
                    std::mem::swap(&mut *slot, &mut next);
                }
            });
        }
    }
}

fn scalar_cap(view:&Input<'_>, plan:&Plan, budget:u32) -> u32 {
    (196608u64+u64::from(plan.expr_count)*20+u64::from(view.n_names())*32
        +u64::from(view.n_exprs())+u64::from(view.n_levels())*12+plan.rows.len() as u64*128).min(u64::from(budget)) as u32
}

#[cfg(test)]
pub(crate) fn lower(view:&Input<'_>,budget:u32,config:CheckConfig,parallel:bool) -> Checked<(SharedEnv, CheckOutcome)> {
    let (env, o, _) = lower_with_options(view, budget, config, parallel, false, false)?;
    Ok((env, o))
}

/// Lower a validated module into `SharedEnv`.
///
/// `--compat lean4` hook point: `compat_lean4` is threaded into
/// `Plan::build_with_options` (see `plan.rs::select_eliminators`).
/// Once Track A/C land the Lean 4 evaluator toggle, also propagate it to
/// `SharedEnv` for `convert.rs::proofs()` (`observed_proof` check).
pub(crate) fn lower_with_options(
    view:&Input<'_>,
    budget:u32,
    config:CheckConfig,
    parallel:bool,
    compat_lean4:bool,
    build_dedup:bool,
) -> Checked<(SharedEnv, CheckOutcome, Option<DedupMeta>)> {
    #[cfg(feature="trace")] let clock=std::time::Instant::now();
    let mut plan = Plan::build_with_options(view, compat_lean4)?;
    #[cfg(feature="trace")] eprintln!("plan: {:?} scalar {} rows, {} exprs",clock.elapsed(),plan.rows.len(),plan.expr_count);
    let sub = IrView {all:*view, rows:&plan.rows};
    let mut cap = scalar_cap(view, &plan, budget);
    let mut arena = ArenaGuard::take(cap as usize);
    let ks_memo = CheckConfig{memo_pow2:config.memo_pow2.min(11)};
    let mut ks = match KernelState::new(&mut arena.buf[..cap as usize], ks_memo, view.n_names(), view.n_levels(),
                                        plan.expr_count, sub.n_decls()) {
        Ok(ks) => ks,
        Err(ErrorKind::ArenaOom) if cap < budget => {
            cap = budget;
            arena.grow(cap as usize);
            KernelState::new(&mut arena.buf[..cap as usize], ks_memo, view.n_names(), view.n_levels(),
                             plan.expr_count, sub.n_decls())?
        }
        Err(e) => return Err(e),
    };
    let preloaded = ks.arena.pos();
    // A nested recursor can acquire a name during the scalar pass.
    // Delay graph construction until its slot is known in that case.
    let (built, sel_res)=std::thread::scope(|scope| -> Checked<(Option<Graph>, Checked<()>)> {
        let helper=if parallel && view.n_exprs()>=8192 && plan.auxiliary.is_empty() {
            std::thread::Builder::new().spawn_scoped(scope,||graph(view,&plan)).ok()
        } else {None};
        let res = crate::decls::selected(&mut ks, &sub,&plan.scalar);
        let built = helper.map(|t|t.join().map_err(|_|ErrorKind::Other)?).transpose()?;
        Ok((built, res))
    })?;
    if sel_res == Err(ErrorKind::ArenaOom) && cap < budget {
        let peak = ks.arena.peak();
        drop(ks);
        arena.record_usage(cap as usize, peak);
        cap = budget;
        arena.grow(cap as usize);
        ks = KernelState::new(&mut arena.buf[..cap as usize], ks_memo, view.n_names(), view.n_levels(),
                              plan.expr_count, sub.n_decls())?;
        crate::decls::selected(&mut ks, &sub,&plan.scalar)?;
    } else {
        sel_res?;
    }
    #[cfg(feature="trace")] eprintln!("scalar: {:?} peak={} visits={}",clock.elapsed(),ks.arena.peak(),ks.exprs_visited);
    let mut old: Vec<(u32, u32)> = Vec::new();
    let mut last = preloaded.saturating_sub(1);
    let nmap = ks.arena.slice(ks.nmap_off,view.n_names())?;
    for (raw_idx, &nm) in nmap.iter().enumerate() {
        // InternPool allocates new names monotonically. A backwards index is
        // either one of the few reserved primitive names or an input alias.
        if nm < preloaded {
            if old.iter().any(|&(k, _)| k == nm) {return Err(ErrorKind::Other);}
            old.push((nm, raw_idx as u32));
        } else if nm<=last {return Err(ErrorKind::Other);}
        else {last=nm;}
    }
    let mut keys = plan.entries.iter().map(|e|nmap.get(e.name as usize).copied().unwrap_or(SENTINEL)).collect::<Vec<_>>();
    for &(ind,rec) in &plan.recursors {
        let nm = ks.pool.intern_name_str(&mut ks.arena,keys[ind as usize],"rec")?;
        let key = &mut keys[rec as usize];
        if *key!=SENTINEL && *key!=nm {return Err(ErrorKind::AlreadyDeclared);}
        *key = nm;
    }
    for (id,nm) in plan.quot.into_iter().zip([ks.nm_quot,ks.nm_quot_mk,ks.nm_quot_lift,ks.nm_quot_ind]) {
        if id!=0 {keys[id as usize]=nm;}
    }
    // Nested recursors are numbered consecutively by the scalar checker.
    // Only import actual REC entries. A spelling alone grants no authority.
    for j in 0..plan.recursors.len() {
        let (ind,_) = plan.recursors[j];
        let parent = plan.entries[ind as usize];
        let mut buf = [b'r', b'e', b'c', b'_', 0, 0];
        for k in 1u8..=64 {
            let suffix = if k < 10 {
                buf[4] = b'0' + k;
                &buf[..5]
            } else {
                buf[4] = b'0' + k / 10;
                buf[5] = b'0' + k % 10;
                &buf[..6]
            };
            let s = std::str::from_utf8(suffix).unwrap();
            let nm = ks.pool.intern_name_str(&mut ks.arena,keys[ind as usize],s)?;
            let Some(off) = ks.env.lookup(&ks.arena,nm)? else {break};
            let h = ks.env.read_header(&ks.arena,off)?;
            if h.kind!=CONST_REC {break;}
            let raw = plan.auxiliary.iter().find_map(|&(n,p)| {
                (p==parent.name && ks.arena.get(ks.nmap_off+n)==Ok(nm)).then_some(n)
            }).unwrap_or(SENTINEL);
            plan.bind(parent.row,raw,CONST_REC | (parent.flags & crate::plan::NON_SAFE),(0,0),SENTINEL,SENTINEL)?;
            keys.push(nm);
        }
    }
    let nmap = ks.arena.slice(ks.nmap_off,view.n_names())?;
    let mut in_rows = vec![false; view.n_decls() as usize];
    for &r in &plan.rows {
        in_rows[r as usize] = true;
    }
    let mut names = RawMap::with_capacity(keys.len());
    for (i,&nm) in keys.iter().enumerate().skip(1) {
        if nm==SENTINEL || names.insert(nm,i as u32).is_some() {return Err(ErrorKind::AlreadyDeclared);}
        // This also accounts for synthesized names (nested recursors).
        if !in_rows[plan.entries[i].row as usize] && ks.env.contains(&ks.arena,nm)? {
            return Err(ErrorKind::AlreadyDeclared);
        }
    }
    // Delayed substitutions can fit where eager v1 instantiation cannot.
    // Reserve headroom for its fixed tables, wire nodes and headers. This
    // estimate only selects replay. It never manufactures an OOM verdict.
    let reserved = u64::from(budget)/5 + 10*u64::from(view.n_exprs())
        +16*u64::from(view.n_names()) + 48*u64::from(view.n_decls())
        +8*u64::from(view.n_levels()) + u64::from(view.n_level_lists())
        +u64::from(view.n_name_lists());
    let Graph {mut env,arities,seen,multi,scanned}=match built {Some(g)=>g,None=>graph(view,&plan)?};
    env.substitution_limit=u64::from(budget).saturating_sub(reserved)/6;
    env.entries=plan.entries;
    env.axioms=plan.axioms;
    // The preceding injectivity check on nmap makes this an exact
    // renaming of the raw level parameters checked by graph().
    for n in &mut env.params {*n=nmap[*n as usize];}
    for &a in &env.axioms {
        env.sorry |= ks.pool.is_sorry_ax(&ks.arena,nmap[a as usize])?;
    }
    let builtin = |nm:u32| names.get(nm).unwrap_or(0);
    let string_is_mk = match ks.env.lookup(&ks.arena, ks.nm_string)? {
        Some(off) => {
            let h = ks.env.read_header(&ks.arena, off)?;
            if h.kind == CONST_INDUCT {
                let d = ks.env.read_induct(&ks.arena, off)?;
                d.ctors_len == 1 && ks.arena.get(d.ctors_off)? == ks.nm_string_mk
            } else {
                false
            }
        }
        None => false,
    };
    env.builtins = Builtins {
        nat:plan.nat,string:plan.string,zero:builtin(ks.nm_nat_zero),succ:builtin(ks.nm_nat_succ),
        bool_true:builtin(ks.nm_bool_true),bool_false:builtin(ks.nm_bool_false),
        char_ty:builtin(ks.nm_char),char_of_nat:builtin(ks.nm_char_of_nat),
        list_nil:builtin(ks.nm_list_nil),list_cons:builtin(ks.nm_list_cons),
        list_nil_0:SENTINEL,list_cons_0:SENTINEL,
        string_mk:builtin(ks.nm_string_mk),string_of_list:plan.string_of_list,
        string_is_mk,
        nat_ops:[ks.nm_nat_add,ks.nm_nat_sub,ks.nm_nat_mul,ks.nm_nat_pow,ks.nm_nat_div,ks.nm_nat_mod,ks.nm_nat_beq,ks.nm_nat_ble].map(builtin),
        quot:plan.quot
    };
    let mut ks_names = KsNameMap::new(if build_dedup { nmap } else { &[] }, preloaded, &old);
    let mut dedup_meta = if build_dedup {
        let mut dm = DedupMeta::from_view(view, compat_lean4)?;
        dm.entry_name.reserve(env.entries.len());
        dm.entry_name.push(0);
        for (i, e) in env.entries.iter().enumerate().skip(1) {
            let nid = if e.name != SENTINEL {
                e.name
            } else if let Some(raw_idx) = ks_names.get(keys[i]) {
                raw_idx
            } else {
                dm.intern_ks_name(&ks, keys[i], &mut ks_names, 0)?
            };
            dm.entry_name.push(nid);
        }
        Some(dm)
    } else {
        None
    };
    let mut import = Import {
        ks:&ks,
        names,
        exprs:RawMap::with_capacity((plan.recursors.len()*16).max(64)),
        levels:RawMap::with_capacity((view.n_levels() as usize).max(16)),
        dedup: dedup_meta.as_mut(),
        ks_names,
    };
    for i in 0..view.n_levels() {
        let l = match view.level(i).ok_or(ErrorKind::MalformedIr)? {
            LevelRef::Zero => LevelView::Zero,
            LevelRef::Param(n) => LevelView::Param(nmap[n as usize]),
            LevelRef::Succ(a) => LevelView::Succ(a),
            LevelRef::Max(a,b) => LevelView::Max(a,b),
            LevelRef::IMax(a,b) => LevelView::IMax(a,b),
        };
        env.levels.push(l);
        import.levels.insert(ks.arena.get(ks.lmap_off+i)?,i);
    }
    // Discharge all pending signature constraints before evaluation. The raw
    // expression IDs are exactly their wire positions. Generated nodes
    // can then append directly, with no zero-filled prefix or relocation.
    let mut headers=Vec::new();
    for (id,&nm) in keys.iter().enumerate().skip(1) {
        let entry=&mut env.entries[id];
        if entry.kind()<CONST_QUOT {continue;}
        let off=ks.env.lookup(&ks.arena,nm)?.ok_or(ErrorKind::UnknownConstant)?;
        let header = ks.env.read_header(&ks.arena,off)?;
        if entry.kind()!=header.kind || entry.is_safe()==header.is_non_safe() {return Err(ErrorKind::Other);}
        if matches!(entry.kind(), CONST_QUOT|CONST_REC) {
            if header.lparams_len >= 1 << (32-ARITY_SHIFT) {return Err(ErrorKind::Other);}
            entry.flags |= header.lparams_len << ARITY_SHIFT;
        }
        headers.push((id,header));
    }
    #[cfg(feature="trace")] eprintln!("headers: {:?} {} objects",clock.elapsed(),headers.len());
    for (id,arity) in arities {
        if env.entry(id).arity()!=arity {return Err(ErrorKind::LevelParamArity);}
    }
    env.group_tasks();
    for (id,h) in headers {import.hydrate(&mut env,id,h)?;}
    let (list_nil, list_cons) = (env.builtins.list_nil, env.builtins.list_cons);
    if list_nil != 0
        && list_cons != 0
        && env.entry(list_nil).arity() == 1
        && env.entry(list_cons).arity() == 1
        && env.nodes.len() + 2 < MAX_NODES
    {
        let z_lvl = env
            .levels
            .iter()
            .position(|l| matches!(l, LevelView::Zero))
            .map(|i| i as u32)
            .unwrap_or_else(|| {
                let i = env.levels.len() as u32;
                env.levels.push(LevelView::Zero);
                i
            });
        let z_list = env.lists.len() as u32;
        env.lists.push(z_lvl);
        env.builtins.list_nil_0 = env.append(Node::new(CONST, list_nil, z_list, 1))?;
        env.builtins.list_cons_0 = env.append(Node::new(CONST, list_cons, z_list, 1))?;
    }
    env.compat_lean4 = compat_lean4;
    if !compat_lean4 {
        for entry in &env.entries {
            if entry.kind()!=CONST_REC {continue;}
            let r=&env.rec[entry.value as usize];
            let ind=env.entry(r.ind);
            if ind.kind()!=CONST_INDUCT {return Err(ErrorKind::InvalidInduct);}
            let meta=&mut env.ind[ind.value as usize];
            if !meta.positive_sort && !r.rules.is_empty() && r.k_type==SENTINEL && entry.arity()>ind.arity() {
                meta.observed_proof=true;
            }
        }
    }
    let ks_peak = ks.arena.peak();
    let ks_exprs = ks.exprs_visited;
    let defeq_m = (ks.defeq_memo.hits, ks.defeq_memo.misses, ks.defeq_memo.evictions);
    let whnf_m = (ks.whnf_memo.hits, ks.whnf_memo.misses, ks.whnf_memo.evictions);
    let infer_m = (ks.infer_memo.hits, ks.infer_memo.misses, ks.infer_memo.evictions);
    drop(ks);
    arena.record_usage(cap as usize, ks_peak);
    env.live_variables();
    env.templates();
    env.mark_non_prop_with(seen, multi, scanned);
    env.encode();
    #[cfg(feature="trace")] eprintln!("lower: {:?} {} tasks, {} nodes",clock.elapsed(),env.tasks.len(),env.nodes.len());
    let o = CheckOutcome {
        accepted:true, arena_words_budget:budget, arena_words_peak:ks_peak, decls_checked:view.n_decls(),
        exprs_visited:ks_exprs, error_kind:None, ir_error:None, first_error_decl_idx:None,
        first_error_name_idx:None, has_sorry_ax:env.sorry, memo_pow2:config.memo_pow2,
        memo_hits:defeq_m.0, memo_misses:defeq_m.1, memo_evictions:defeq_m.2,
        whnf_hits:whnf_m.0, whnf_misses:whnf_m.1, whnf_evictions:whnf_m.2,
        infer_hits:infer_m.0, infer_misses:infer_m.1, infer_evictions:infer_m.2,
        used_axioms_count:env.axioms.len() as u32
    };
    Ok((env,o,dedup_meta))
}

#[cfg(test)]
mod ks_name_map_tests {
    use super::*;

    #[test]
    fn ks_name_map_handles_scattered_old_and_extra() {
        let preloaded = 100u32;
        let nmap = [10u32, 100, 105, 5, 110, 120, 42, 150, 199, 7];
        let old = [(10u32, 0u32), (5, 3), (42, 6), (7, 9)];
        let mut map = KsNameMap::new(&nmap, preloaded, &old);
        for (i, &k) in nmap.iter().enumerate() {
            assert_eq!(map.get(k), Some(i as u32), "key {k}");
        }
        for miss in [0u32, 6, 99, 101, 109, 121, 200, 999] {
            assert_eq!(map.get(miss), None, "miss {miss}");
        }
        map.insert(250, 77);
        assert_eq!(map.get(250), Some(77));
        assert_eq!(map.get(120), Some(5));
    }
}
