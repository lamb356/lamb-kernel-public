#![forbid(unsafe_code)]

//! Transitive `.olean` module loader, lazy `ConstantInfo`/`Expr`/`Level`/`Name` decoder,
//! and exact `lean_export_ir.lean`-compatible `Slice`/`Full` exporter.

use std::collections::{HashMap, HashSet};
use std::ffi::OsString;
use std::path::{Path, PathBuf};

use lamb_kernel_core::ir::{BinderInfo, DeclSafety, RedHints, MAX_NAT_LIT_DIGITS};

use crate::ir_codec::{
    canonicalize_doc, emit_canonical_json, sha256_hex_string, DeclNode, ExprNode, IndCtorNode,
    IndTypeNode, IrDoc, LevelNode, MutDefItemNode, NameNode,
};
use crate::region::{CompactedRegion, RegionChain};
use crate::{ExportMode, ExportResult, OleanError};

/// Global interned Lean `Name` pool across all loaded modules.
pub struct NamePool {
    pub names: Vec<NameNode>,
    map: HashMap<NameNode, u32>,
}

impl NamePool {
    pub fn new() -> Self {
        let mut map = HashMap::new();
        map.insert(NameNode::Anon, 0);
        Self {
            names: vec![NameNode::Anon],
            map,
        }
    }

    pub fn intern_str(&mut self, parent: u32, seg: &str) -> Result<u32, OleanError> {
        if seg.is_empty() {
            return Err(OleanError::Format("empty Name.str segment".into()));
        }
        let key = NameNode::Str {
            p: parent,
            s: seg.to_string(),
        };
        if let Some(&id) = self.map.get(&key) {
            return Ok(id);
        }
        let id = u32::try_from(self.names.len())
            .map_err(|_| OleanError::Format("name table overflow".into()))?;
        self.names.push(key.clone());
        self.map.insert(key, id);
        Ok(id)
    }

    pub fn intern_num(&mut self, parent: u32, num: u64) -> Result<u32, OleanError> {
        let key = NameNode::Num { p: parent, n: num };
        if let Some(&id) = self.map.get(&key) {
            return Ok(id);
        }
        let id = u32::try_from(self.names.len())
            .map_err(|_| OleanError::Format("name table overflow".into()))?;
        self.names.push(key.clone());
        self.map.insert(key, id);
        Ok(id)
    }

    pub fn intern_dotted(&mut self, dotted: &str) -> Result<u32, OleanError> {
        if dotted.is_empty() {
            return Err(OleanError::Format("empty module/constant name".into()));
        }
        let mut cur = 0u32;
        for seg in dotted.split('.') {
            if seg.is_empty() {
                return Err(OleanError::Format(format!(
                    "empty segment in dotted name '{}'",
                    dotted
                )));
            }
            cur = self.intern_str(cur, seg)?;
        }
        Ok(cur)
    }

    pub fn format_name(&self, mut id: u32) -> String {
        let mut segs: Vec<String> = Vec::new();
        while id != 0 {
            match &self.names[id as usize] {
                NameNode::Anon => break,
                NameNode::Str { p, s } => {
                    segs.push(s.clone());
                    id = *p;
                }
                NameNode::Num { p, n } => {
                    segs.push(n.to_string());
                    id = *p;
                }
            }
        }
        segs.reverse();
        segs.join(".")
    }

    pub fn module_rel_path(&self, mut id: u32) -> Result<PathBuf, OleanError> {
        if id == 0 {
            return Err(OleanError::Format("anonymous module name".into()));
        }
        let mut segs: Vec<&str> = Vec::new();
        while id != 0 {
            match &self.names[id as usize] {
                NameNode::Anon => break,
                NameNode::Str { p, s } => {
                    if s.is_empty()
                        || s == "."
                        || s == ".."
                        || s.contains('/')
                        || s.contains('\\')
                        || s.contains('\0')
                    {
                        return Err(OleanError::Format(format!(
                            "unsafe module path segment '{}'",
                            s
                        )));
                    }
                    segs.push(s.as_str());
                    id = *p;
                }
                NameNode::Num { .. } => {
                    return Err(OleanError::Format(
                        "numeric segment not allowed in module path".into(),
                    ));
                }
            }
        }
        segs.reverse();
        let mut rel = PathBuf::new();
        for (i, seg) in segs.iter().enumerate() {
            if i + 1 == segs.len() {
                rel.push(format!("{}.olean", seg));
            } else {
                rel.push(seg);
            }
        }
        Ok(rel)
    }
}

/// Iteratively decode a Lean `Name` pointer into `NamePool`, rejecting cycles.
pub fn decode_name(
    chain: &RegionChain,
    root_ptr: u64,
    pool: &mut NamePool,
    memo: &mut HashMap<u64, u32>,
) -> Result<u32, OleanError> {
    if RegionChain::is_scalar(root_ptr) {
        if RegionChain::unbox_scalar(root_ptr) == 0 {
            return Ok(0);
        }
        return Err(OleanError::Format(format!(
            "invalid scalar Name tag {}",
            RegionChain::unbox_scalar(root_ptr)
        )));
    }
    if let Some(&id) = memo.get(&root_ptr) {
        return Ok(id);
    }

    enum PendingName {
        Str(u64, String),
        Num(u64, u64),
    }

    let mut chain_stack: Vec<PendingName> = Vec::new();
    let mut visiting: HashSet<u64> = HashSet::new();
    let mut cur = root_ptr;
    let base_id = loop {
        if RegionChain::is_scalar(cur) {
            if RegionChain::unbox_scalar(cur) == 0 {
                break 0u32;
            }
            return Err(OleanError::Format(format!(
                "invalid scalar Name tag {}",
                RegionChain::unbox_scalar(cur)
            )));
        }
        if let Some(&id) = memo.get(&cur) {
            break id;
        }
        if !visiting.insert(cur) {
            return Err(OleanError::Format(format!(
                "cyclic pointer 0x{:x} in Lean Name",
                cur
            )));
        }
        let ctor = chain.read_ctor(cur)?;
        match ctor.tag {
            0 => {
                memo.insert(cur, 0);
                break 0u32;
            }
            1 => {
                if ctor.num_objs != 2 {
                    return Err(OleanError::Format(format!(
                        "corrupt Name.str at 0x{:x}: num_objs={}",
                        cur, ctor.num_objs
                    )));
                }
                let parent_ptr = ctor.obj(0)?;
                let seg = chain.read_string(ctor.obj(1)?)?.to_string();
                chain_stack.push(PendingName::Str(cur, seg));
                cur = parent_ptr;
            }
            2 => {
                if ctor.num_objs != 2 {
                    return Err(OleanError::Format(format!(
                        "corrupt Name.num at 0x{:x}: num_objs={}",
                        cur, ctor.num_objs
                    )));
                }
                let parent_ptr = ctor.obj(0)?;
                let num = chain.read_nat_u64(ctor.obj(1)?)?;
                chain_stack.push(PendingName::Num(cur, num));
                cur = parent_ptr;
            }
            other => {
                return Err(OleanError::Format(format!(
                    "invalid Name tag {} at 0x{:x}",
                    other, cur
                )));
            }
        }
    };

    let mut parent_id = base_id;
    for item in chain_stack.into_iter().rev() {
        match item {
            PendingName::Str(ptr, seg) => {
                parent_id = pool.intern_str(parent_id, &seg)?;
                memo.insert(ptr, parent_id);
            }
            PendingName::Num(ptr, num) => {
                parent_id = pool.intern_num(parent_id, num)?;
                memo.insert(ptr, parent_id);
            }
        }
    }
    Ok(parent_id)
}

fn append_suffix(path: &Path, suffix: &str) -> PathBuf {
    let mut os: OsString = path.as_os_str().to_os_string();
    os.push(suffix);
    PathBuf::from(os)
}

fn find_olean_file(
    rel: &Path,
    search_paths: &[&Path],
    prefix_cache: &mut HashMap<OsString, Vec<usize>>,
) -> Result<PathBuf, OleanError> {
    if let Some(first_comp) = rel.components().next() {
        let top_os = first_comp.as_os_str().to_os_string();
        let indices = prefix_cache.entry(top_os.clone()).or_insert_with(|| {
            let mut v = Vec::new();
            for (idx, dir) in search_paths.iter().enumerate() {
                if dir.join(&top_os).exists() {
                    v.push(idx);
                }
            }
            v
        });
        for &idx in indices.iter() {
            let cand = search_paths[idx].join(rel);
            if cand.is_file() {
                return Ok(cand);
            }
        }
    } else {
        for dir in search_paths {
            let cand = dir.join(rel);
            if cand.is_file() {
                return Ok(cand);
            }
        }
    }
    Err(OleanError::Io(format!(
        "module '{}' not found in search paths",
        rel.display()
    )))
}

struct LoadedModule {
    chain: RegionChain,
    name_memo: HashMap<u64, u32>,
    level_memo: HashMap<u64, u32>,
    expr_memo: HashMap<u64, u32>,
    imports: Vec<u32>,
    const_names: Vec<u32>,
    const_ptrs: Vec<u64>,
}

impl LoadedModule {
    fn from_chain(chain: RegionChain, pool: &mut NamePool) -> Result<Self, OleanError> {
        let mut name_memo = HashMap::new();
        let root_ptr = chain.active_root_ptr();
        let root = chain.read_ctor(root_ptr)?;
        if root.tag != 0 || root.num_objs != 5 || root.scalars().is_empty() {
            return Err(OleanError::Format(format!(
                "corrupt ModuleData root at 0x{:x}: tag={} objs={} sc={}",
                root_ptr,
                root.tag,
                root.num_objs,
                root.scalars().len()
            )));
        }

        // Decode imports
        let imp_arr = chain.read_array(root.obj(0)?)?;
        let mut imports = Vec::with_capacity(imp_arr.len());
        for i in 0..imp_arr.len() {
            let imp_ptr = imp_arr.get(i)?;
            let imp_ctor = chain.read_ctor(imp_ptr)?;
            if imp_ctor.tag != 0 || imp_ctor.num_objs != 1 || imp_ctor.scalars().len() < 3 {
                return Err(OleanError::Format(format!(
                    "corrupt Import at 0x{:x}",
                    imp_ptr
                )));
            }
            let mod_nm = decode_name(&chain, imp_ctor.obj(0)?, pool, &mut name_memo)?;
            imports.push(mod_nm);
        }

        // Decode constNames and raw ConstantInfo pointers
        let cnames_arr = chain.read_array(root.obj(1)?)?;
        let consts_arr = chain.read_array(root.obj(2)?)?;
        if cnames_arr.len() != consts_arr.len() {
            return Err(OleanError::Format(format!(
                "ModuleData constNames len {} != constants len {}",
                cnames_arr.len(),
                consts_arr.len()
            )));
        }
        let mut const_names = Vec::with_capacity(cnames_arr.len());
        let mut const_ptrs = Vec::with_capacity(consts_arr.len());
        for i in 0..cnames_arr.len() {
            let cn = decode_name(&chain, cnames_arr.get(i)?, pool, &mut name_memo)?;
            const_names.push(cn);
            const_ptrs.push(consts_arr.get(i)?);
        }

        Ok(Self {
            chain,
            name_memo,
            level_memo: HashMap::new(),
            expr_memo: HashMap::new(),
            imports,
            const_names,
            const_ptrs,
        })
    }

    fn load_from_path(olean_path: &Path, pool: &mut NamePool) -> Result<Self, OleanError> {
        let main = CompactedRegion::from_mmap(olean_path)?;
        let mut chain = RegionChain::new(main);
        let main_root = chain.read_ctor(chain.main_root_ptr())?;
        if main_root.tag != 0 || main_root.num_objs != 5 || main_root.scalars().is_empty() {
            return Err(OleanError::Format(format!(
                "corrupt primary ModuleData in '{}'",
                olean_path.display()
            )));
        }
        let is_module = main_root.scalar_u8(0)? != 0;
        if is_module {
            // Lean module system: load .olean.server and .olean.private chained on top of .olean.
            let server_path = append_suffix(olean_path, ".server");
            let priv_path = append_suffix(olean_path, ".private");
            if server_path.is_file() {
                let server = CompactedRegion::from_mmap_dependent(&server_path)?;
                chain.push_dependent(server)?;
            }
            if priv_path.is_file() {
                let priv_reg = CompactedRegion::from_mmap_dependent(&priv_path)?;
                chain.push_dependent(priv_reg)?;
            }
        }
        Self::from_chain(chain, pool)
    }

    fn decode_name(&mut self, ptr: u64, pool: &mut NamePool) -> Result<u32, OleanError> {
        decode_name(&self.chain, ptr, pool, &mut self.name_memo)
    }

    fn decode_name_list(&mut self, ptr: u64, pool: &mut NamePool) -> Result<Vec<u32>, OleanError> {
        let ptrs = self.chain.read_list_ptrs(ptr)?;
        let mut out = Vec::with_capacity(ptrs.len());
        for p in ptrs {
            out.push(self.decode_name(p, pool)?);
        }
        Ok(out)
    }
}

#[derive(Clone, Copy)]
struct ConstRef {
    mod_idx: usize,
    ci_tag: u8,
    val_ptr: u64,
}

fn decode_safety(b: u8) -> Result<DeclSafety, OleanError> {
    // Lean `inductive DefinitionSafety | unsafe | safe | partial`
    match b {
        0 => Ok(DeclSafety::Unsafe),
        1 => Ok(DeclSafety::Safe),
        2 => Ok(DeclSafety::Partial),
        other => Err(OleanError::Format(format!(
            "invalid DefinitionSafety byte {}",
            other
        ))),
    }
}

fn decode_binder_info(b: u8) -> Result<BinderInfo, OleanError> {
    BinderInfo::from_u32(b as u32)
        .ok_or_else(|| OleanError::Format(format!("invalid BinderInfo byte {}", b)))
}

fn decode_hints(chain: &RegionChain, ptr: u64) -> Result<RedHints, OleanError> {
    if RegionChain::is_scalar(ptr) {
        match RegionChain::unbox_scalar(ptr) {
            0 => Ok(RedHints::Opaque),
            1 => Ok(RedHints::Abbrev),
            other => Err(OleanError::Format(format!(
                "invalid scalar ReducibilityHints tag {}",
                other
            ))),
        }
    } else {
        let ctor = chain.read_ctor(ptr)?;
        match ctor.tag {
            0 => Ok(RedHints::Opaque),
            1 => Ok(RedHints::Abbrev),
            2 => Ok(RedHints::Regular(ctor.scalar_u32(0)?)),
            other => Err(OleanError::Format(format!(
                "invalid ReducibilityHints ctor tag {}",
                other
            ))),
        }
    }
}

struct EnvExporter {
    pool: NamePool,
    modules: Vec<LoadedModule>,
    const_map: HashMap<u32, ConstRef>,
    const2mod: HashMap<u32, usize>,
    target_mod_idx: usize,
    mode: ExportMode,

    // Special constant NameIds for implicit literal deps & Quot.
    nat_id: u32,
    str_dep_ids: [u32; 4],
    eq_id: u32,
    quot_id: u32,

    // Raw IR accumulation tables (canonicalized afterwards).
    levels: Vec<LevelNode>,
    level_intern: HashMap<LevelNode, u32>,
    exprs: Vec<ExprNode>,
    expr_intern: HashMap<ExprNode, u32>,
    decls: Vec<DeclNode>,

    emitted_leaders: HashSet<u32>,
    in_progress: HashSet<u32>,
    quot_emitted: bool,
}

impl EnvExporter {
    fn intern_level_node(&mut self, node: LevelNode) -> Result<u32, OleanError> {
        if let Some(&id) = self.level_intern.get(&node) {
            return Ok(id);
        }
        let id = u32::try_from(self.levels.len())
            .map_err(|_| OleanError::Format("level table overflow".into()))?;
        self.levels.push(node.clone());
        self.level_intern.insert(node, id);
        Ok(id)
    }

    fn intern_expr_node(&mut self, node: ExprNode) -> Result<u32, OleanError> {
        if let Some(&id) = self.expr_intern.get(&node) {
            return Ok(id);
        }
        let id = u32::try_from(self.exprs.len())
            .map_err(|_| OleanError::Format("expr table overflow".into()))?;
        self.exprs.push(node.clone());
        self.expr_intern.insert(node, id);
        Ok(id)
    }

    /// Iteratively decode a Lean `Level` pointer from module `mod_idx`, detecting cycles.
    fn decode_level(&mut self, mod_idx: usize, root_ptr: u64) -> Result<u32, OleanError> {
        if RegionChain::is_scalar(root_ptr) {
            if RegionChain::unbox_scalar(root_ptr) == 0 {
                return Ok(0);
            }
            return Err(OleanError::Format(format!(
                "invalid scalar Level tag {}",
                RegionChain::unbox_scalar(root_ptr)
            )));
        }
        if let Some(&id) = self.modules[mod_idx].level_memo.get(&root_ptr) {
            return Ok(id);
        }

        let mut stack: Vec<(u64, bool)> = vec![(root_ptr, false)];
        let mut visiting: HashSet<u64> = HashSet::new();

        while let Some((ptr, expanded)) = stack.pop() {
            if RegionChain::is_scalar(ptr) {
                if RegionChain::unbox_scalar(ptr) != 0 {
                    return Err(OleanError::Format(format!(
                        "invalid scalar Level tag {}",
                        RegionChain::unbox_scalar(ptr)
                    )));
                }
                continue;
            }
            if self.modules[mod_idx].level_memo.contains_key(&ptr) {
                visiting.remove(&ptr);
                continue;
            }
            if !expanded {
                if !visiting.insert(ptr) {
                    return Err(OleanError::Format(format!(
                        "cyclic pointer 0x{:x} in Lean Level",
                        ptr
                    )));
                }
                stack.push((ptr, true));
                let ctor = self.modules[mod_idx].chain.read_ctor(ptr)?;
                match ctor.tag {
                    0 => {}
                    1 => {
                        if ctor.num_objs != 1 {
                            return Err(OleanError::Format("corrupt Level.succ".into()));
                        }
                        let a = ctor.obj(0)?;
                        if !RegionChain::is_scalar(a)
                            && !self.modules[mod_idx].level_memo.contains_key(&a)
                        {
                            if visiting.contains(&a) {
                                return Err(OleanError::Format(format!(
                                    "cyclic pointer 0x{:x} in Lean Level",
                                    a
                                )));
                            }
                            stack.push((a, false));
                        }
                    }
                    2 | 3 => {
                        if ctor.num_objs != 2 {
                            return Err(OleanError::Format("corrupt Level.max/imax".into()));
                        }
                        let a = ctor.obj(0)?;
                        let b = ctor.obj(1)?;
                        for child in [b, a] {
                            if !RegionChain::is_scalar(child)
                                && !self.modules[mod_idx].level_memo.contains_key(&child)
                            {
                                if visiting.contains(&child) {
                                    return Err(OleanError::Format(format!(
                                        "cyclic pointer 0x{:x} in Lean Level",
                                        child
                                    )));
                                }
                                stack.push((child, false));
                            }
                        }
                    }
                    4 => {
                        if ctor.num_objs != 1 {
                            return Err(OleanError::Format("corrupt Level.param".into()));
                        }
                    }
                    5 => {
                        return Err(OleanError::Format(
                            "forbidden Level.mvar in kernel IR".into(),
                        ));
                    }
                    other => {
                        return Err(OleanError::Format(format!(
                            "invalid Level tag {} at 0x{:x}",
                            other, ptr
                        )));
                    }
                }
            } else {
                let (tag, o0, o1) = {
                    let ctor = self.modules[mod_idx].chain.read_ctor(ptr)?;
                    let o0 = if ctor.num_objs >= 1 { ctor.obj(0)? } else { 0 };
                    let o1 = if ctor.num_objs >= 2 { ctor.obj(1)? } else { 0 };
                    (ctor.tag, o0, o1)
                };
                let lookup_lvl = |m: &LoadedModule, p: u64| -> Result<u32, OleanError> {
                    if RegionChain::is_scalar(p) {
                        if RegionChain::unbox_scalar(p) == 0 {
                            Ok(0)
                        } else {
                            Err(OleanError::Format("invalid scalar Level".into()))
                        }
                    } else {
                        m.level_memo
                            .get(&p)
                            .copied()
                            .ok_or_else(|| OleanError::Format("missing child level".into()))
                    }
                };
                let node = match tag {
                    0 => LevelNode::Zero,
                    1 => LevelNode::Succ(lookup_lvl(&self.modules[mod_idx], o0)?),
                    2 => LevelNode::Max(
                        lookup_lvl(&self.modules[mod_idx], o0)?,
                        lookup_lvl(&self.modules[mod_idx], o1)?,
                    ),
                    3 => LevelNode::IMax(
                        lookup_lvl(&self.modules[mod_idx], o0)?,
                        lookup_lvl(&self.modules[mod_idx], o1)?,
                    ),
                    4 => {
                        let m = &mut self.modules[mod_idx];
                        let nm = decode_name(&m.chain, o0, &mut self.pool, &mut m.name_memo)?;
                        LevelNode::Param(nm)
                    }
                    _ => unreachable!(),
                };
                let id = self.intern_level_node(node)?;
                self.modules[mod_idx].level_memo.insert(ptr, id);
                visiting.remove(&ptr);
            }
        }
        self.modules[mod_idx]
            .level_memo
            .get(&root_ptr)
            .copied()
            .ok_or_else(|| OleanError::Format("failed to decode Level".into()))
    }

    /// Iteratively decode a Lean `Expr` pointer from module `mod_idx`, stripping `Expr.mdata`
    /// and rejecting cycles / `fvar` / `mvar`.
    fn decode_expr(&mut self, mod_idx: usize, root_ptr: u64) -> Result<u32, OleanError> {
        if let Some(&id) = self.modules[mod_idx].expr_memo.get(&root_ptr) {
            return Ok(id);
        }

        let mut stack: Vec<(u64, bool)> = vec![(root_ptr, false)];
        let mut visiting: HashSet<u64> = HashSet::new();

        while let Some((ptr, expanded)) = stack.pop() {
            if self.modules[mod_idx].expr_memo.contains_key(&ptr) {
                visiting.remove(&ptr);
                continue;
            }
            if !expanded {
                if !visiting.insert(ptr) {
                    return Err(OleanError::Format(format!(
                        "cyclic pointer 0x{:x} in Lean Expr",
                        ptr
                    )));
                }
                stack.push((ptr, true));
                let ctor = self.modules[mod_idx].chain.read_ctor(ptr)?;
                let mut children: [u64; 3] = [0; 3];
                let mut n_children = 0usize;
                match ctor.tag {
                    0 => {
                        if ctor.num_objs != 1 {
                            return Err(OleanError::Format("corrupt Expr.bvar".into()));
                        }
                    }
                    1 => {
                        return Err(OleanError::Format(
                            "forbidden Expr.fvar in kernel IR".into(),
                        ));
                    }
                    2 => {
                        return Err(OleanError::Format(
                            "forbidden Expr.mvar in kernel IR".into(),
                        ));
                    }
                    3 => {
                        if ctor.num_objs != 1 {
                            return Err(OleanError::Format("corrupt Expr.sort".into()));
                        }
                    }
                    4 => {
                        if ctor.num_objs != 2 {
                            return Err(OleanError::Format("corrupt Expr.const".into()));
                        }
                    }
                    5 => {
                        if ctor.num_objs != 2 {
                            return Err(OleanError::Format("corrupt Expr.app".into()));
                        }
                        children[0] = ctor.obj(1)?;
                        children[1] = ctor.obj(0)?;
                        n_children = 2;
                    }
                    6 | 7 => {
                        if ctor.num_objs != 3 || ctor.scalars().len() < 9 {
                            return Err(OleanError::Format("corrupt Expr.lam/forallE".into()));
                        }
                        children[0] = ctor.obj(2)?;
                        children[1] = ctor.obj(1)?;
                        n_children = 2;
                    }
                    8 => {
                        if ctor.num_objs != 4 || ctor.scalars().len() < 9 {
                            return Err(OleanError::Format("corrupt Expr.letE".into()));
                        }
                        children[0] = ctor.obj(3)?;
                        children[1] = ctor.obj(2)?;
                        children[2] = ctor.obj(1)?;
                        n_children = 3;
                    }
                    9 => {
                        if ctor.num_objs != 1 {
                            return Err(OleanError::Format("corrupt Expr.lit".into()));
                        }
                    }
                    10 => {
                        if ctor.num_objs != 2 {
                            return Err(OleanError::Format("corrupt Expr.mdata".into()));
                        }
                        children[0] = ctor.obj(1)?;
                        n_children = 1;
                    }
                    11 => {
                        if ctor.num_objs != 3 {
                            return Err(OleanError::Format("corrupt Expr.proj".into()));
                        }
                        children[0] = ctor.obj(2)?;
                        n_children = 1;
                    }
                    other => {
                        return Err(OleanError::Format(format!(
                            "invalid Expr tag {} at 0x{:x}",
                            other, ptr
                        )));
                    }
                }
                for &child in &children[..n_children] {
                    if !self.modules[mod_idx].expr_memo.contains_key(&child) {
                        if visiting.contains(&child) {
                            return Err(OleanError::Format(format!(
                                "cyclic pointer 0x{:x} in Lean Expr",
                                child
                            )));
                        }
                        stack.push((child, false));
                    }
                }
            } else {
                let (tag, objs, sc8) = {
                    let ctor = self.modules[mod_idx].chain.read_ctor(ptr)?;
                    let mut objs = [0u64; 4];
                    for i in 0..ctor.num_objs.min(4) {
                        objs[i] = ctor.obj(i)?;
                    }
                    let sc8 = if ctor.scalars().len() > 8 {
                        ctor.scalar_u8(8)?
                    } else {
                        0
                    };
                    (ctor.tag, objs, sc8)
                };

                if tag == 10 {
                    // Strip Expr.mdata transparently!
                    let inner_id = self.modules[mod_idx]
                        .expr_memo
                        .get(&objs[1])
                        .copied()
                        .ok_or_else(|| OleanError::Format("missing mdata inner expr".into()))?;
                    self.modules[mod_idx].expr_memo.insert(ptr, inner_id);
                    visiting.remove(&ptr);
                    continue;
                }

                let node = match tag {
                    0 => {
                        let i = self.modules[mod_idx].chain.read_nat_u64(objs[0])?;
                        if i >= u32::MAX as u64 {
                            return Err(OleanError::Format(format!(
                                "bvar index {} exceeds u32::MAX-1",
                                i
                            )));
                        }
                        ExprNode::BVar(i as u32)
                    }
                    3 => {
                        let l = self.decode_level(mod_idx, objs[0])?;
                        ExprNode::Sort(l)
                    }
                    4 => {
                        let nm = {
                            let m = &mut self.modules[mod_idx];
                            decode_name(&m.chain, objs[0], &mut self.pool, &mut m.name_memo)?
                        };
                        let lvl_ptrs = self.modules[mod_idx].chain.read_list_ptrs(objs[1])?;
                        let mut ls = Vec::with_capacity(lvl_ptrs.len());
                        for lp in lvl_ptrs {
                            ls.push(self.decode_level(mod_idx, lp)?);
                        }
                        ExprNode::Const { name: nm, ls }
                    }
                    5 => {
                        let fn_idx = self.modules[mod_idx].expr_memo[&objs[0]];
                        let arg_idx = self.modules[mod_idx].expr_memo[&objs[1]];
                        ExprNode::App { fn_idx, arg_idx }
                    }
                    6 => {
                        let nm = {
                            let m = &mut self.modules[mod_idx];
                            decode_name(&m.chain, objs[0], &mut self.pool, &mut m.name_memo)?
                        };
                        let bi = decode_binder_info(sc8)?;
                        let ty = self.modules[mod_idx].expr_memo[&objs[1]];
                        let body = self.modules[mod_idx].expr_memo[&objs[2]];
                        ExprNode::Lam {
                            name: nm,
                            bi,
                            ty,
                            body,
                        }
                    }
                    7 => {
                        let nm = {
                            let m = &mut self.modules[mod_idx];
                            decode_name(&m.chain, objs[0], &mut self.pool, &mut m.name_memo)?
                        };
                        let bi = decode_binder_info(sc8)?;
                        let ty = self.modules[mod_idx].expr_memo[&objs[1]];
                        let body = self.modules[mod_idx].expr_memo[&objs[2]];
                        ExprNode::Forall {
                            name: nm,
                            bi,
                            ty,
                            body,
                        }
                    }
                    8 => {
                        let nm = {
                            let m = &mut self.modules[mod_idx];
                            decode_name(&m.chain, objs[0], &mut self.pool, &mut m.name_memo)?
                        };
                        let non_dep = sc8 != 0;
                        let ty = self.modules[mod_idx].expr_memo[&objs[1]];
                        let val = self.modules[mod_idx].expr_memo[&objs[2]];
                        let body = self.modules[mod_idx].expr_memo[&objs[3]];
                        ExprNode::Let {
                            name: nm,
                            non_dep,
                            ty,
                            val,
                            body,
                        }
                    }
                    9 => {
                        let lit_ctor = self.modules[mod_idx].chain.read_ctor(objs[0])?;
                        if lit_ctor.num_objs != 1 {
                            return Err(OleanError::Format("corrupt Literal".into()));
                        }
                        match lit_ctor.tag {
                            0 => {
                                let dec = self.modules[mod_idx]
                                    .chain
                                    .read_nat_decimal(lit_ctor.obj(0)?)?;
                                if dec.len() > MAX_NAT_LIT_DIGITS {
                                    return Err(OleanError::Format(format!(
                                        "nat literal exceeds {} digits ({})",
                                        MAX_NAT_LIT_DIGITS,
                                        dec.len()
                                    )));
                                }
                                ExprNode::LitNat(dec)
                            }
                            1 => {
                                let s = self.modules[mod_idx]
                                    .chain
                                    .read_string(lit_ctor.obj(0)?)?
                                    .to_string();
                                ExprNode::LitStr(s)
                            }
                            other => {
                                return Err(OleanError::Format(format!(
                                    "invalid Literal tag {}",
                                    other
                                )));
                            }
                        }
                    }
                    11 => {
                        let sname = {
                            let m = &mut self.modules[mod_idx];
                            decode_name(&m.chain, objs[0], &mut self.pool, &mut m.name_memo)?
                        };
                        let idx_u64 = self.modules[mod_idx].chain.read_nat_u64(objs[1])?;
                        let idx = u32::try_from(idx_u64).map_err(|_| {
                            OleanError::Format(format!("proj index {} exceeds u32", idx_u64))
                        })?;
                        let s = self.modules[mod_idx].expr_memo[&objs[2]];
                        ExprNode::Proj { sname, idx, s }
                    }
                    _ => unreachable!(),
                };
                let id = self.intern_expr_node(node)?;
                self.modules[mod_idx].expr_memo.insert(ptr, id);
                visiting.remove(&ptr);
            }
        }
        self.modules[mod_idx]
            .expr_memo
            .get(&root_ptr)
            .copied()
            .ok_or_else(|| OleanError::Format("failed to decode Expr".into()))
    }

    /// Collect constant dependencies of an `Expr` in EXACT `lean_export_ir.lean::scanExprDeps` order.
    fn collect_expr_deps(
        &mut self,
        mod_idx: usize,
        root_ptr: u64,
        out_deps: &mut Vec<u32>,
    ) -> Result<(), OleanError> {
        let mut seen_expr: HashSet<u64> = HashSet::new();
        let mut seen_const: HashSet<u32> = HashSet::new();
        let mut stack: Vec<u64> = vec![root_ptr];

        while let Some(ptr) = stack.pop() {
            if !seen_expr.insert(ptr) {
                continue;
            }
            let (tag, objs, lit_tag) = {
                let chain = &self.modules[mod_idx].chain;
                let ctor = chain.read_ctor(ptr)?;
                let mut objs = [0u64; 4];
                for i in 0..ctor.num_objs.min(4) {
                    objs[i] = ctor.obj(i)?;
                }
                let lit_tag = if ctor.tag == 9 {
                    let lc = chain.read_ctor(objs[0])?;
                    lc.tag
                } else {
                    255
                };
                (ctor.tag, objs, lit_tag)
            };

            match tag {
                0 | 3 => {}
                1 => {
                    return Err(OleanError::Format(
                        "forbidden Expr.fvar in kernel IR".into(),
                    ));
                }
                2 => {
                    return Err(OleanError::Format(
                        "forbidden Expr.mvar in kernel IR".into(),
                    ));
                }
                4 => {
                    let nm = {
                        let m = &mut self.modules[mod_idx];
                        decode_name(&m.chain, objs[0], &mut self.pool, &mut m.name_memo)?
                    };
                    if seen_const.insert(nm) {
                        out_deps.push(nm);
                    }
                }
                5 => {
                    // fn first, then arg -> push arg, then fn
                    stack.push(objs[1]);
                    stack.push(objs[0]);
                }
                6 | 7 => {
                    // ty first, then body -> push body, then ty
                    stack.push(objs[2]);
                    stack.push(objs[1]);
                }
                8 => {
                    // ty, val, body -> push body, val, ty
                    stack.push(objs[3]);
                    stack.push(objs[2]);
                    stack.push(objs[1]);
                }
                9 => {
                    if lit_tag == 0 {
                        if self.const_map.contains_key(&self.nat_id)
                            && seen_const.insert(self.nat_id)
                        {
                            out_deps.push(self.nat_id);
                        }
                    } else if lit_tag == 1 {
                        for nm in self.str_dep_ids {
                            if self.const_map.contains_key(&nm) && seen_const.insert(nm) {
                                out_deps.push(nm);
                            }
                        }
                    } else {
                        return Err(OleanError::Format(format!(
                            "invalid Literal tag {}",
                            lit_tag
                        )));
                    }
                }
                10 => {
                    stack.push(objs[1]);
                }
                11 => {
                    let sname = {
                        let m = &mut self.modules[mod_idx];
                        decode_name(&m.chain, objs[0], &mut self.pool, &mut m.name_memo)?
                    };
                    if seen_const.insert(sname) {
                        out_deps.push(sname);
                    }
                    stack.push(objs[2]);
                }
                other => {
                    return Err(OleanError::Format(format!(
                        "invalid Expr tag {} at 0x{:x}",
                        other, ptr
                    )));
                }
            }
        }
        Ok(())
    }

    /// Exact parity with `lean_export_ir.lean::resolveLeader`.
    fn resolve_leader(&mut self, raw_name: u32) -> Result<Option<u32>, OleanError> {
        let Some(&cref) = self.const_map.get(&raw_name) else {
            return Ok(None);
        };
        match cref.ci_tag {
            5 => {
                // inductInfo: iv.all.headD iv.name
                let all_ptr = self.modules[cref.mod_idx]
                    .chain
                    .read_ctor(cref.val_ptr)?
                    .obj(3)?;
                let all = self.modules[cref.mod_idx].decode_name_list(all_ptr, &mut self.pool)?;
                Ok(Some(all.first().copied().unwrap_or(raw_name)))
            }
            6 => {
                // ctorInfo: lookup cv.induct -> iv.all.headD iv.name
                let ind_ptr = self.modules[cref.mod_idx]
                    .chain
                    .read_ctor(cref.val_ptr)?
                    .obj(1)?;
                let ind_nm = self.modules[cref.mod_idx].decode_name(ind_ptr, &mut self.pool)?;
                if let Some(&icref) = self.const_map.get(&ind_nm) {
                    if icref.ci_tag == 5 {
                        let all_ptr = self.modules[icref.mod_idx]
                            .chain
                            .read_ctor(icref.val_ptr)?
                            .obj(3)?;
                        let all = self.modules[icref.mod_idx]
                            .decode_name_list(all_ptr, &mut self.pool)?;
                        return Ok(Some(all.first().copied().unwrap_or(ind_nm)));
                    }
                }
                Ok(Some(ind_nm))
            }
            7 => {
                // recInfo: rv.all.headD rv.name
                let all_ptr = self.modules[cref.mod_idx]
                    .chain
                    .read_ctor(cref.val_ptr)?
                    .obj(1)?;
                let all = self.modules[cref.mod_idx].decode_name_list(all_ptr, &mut self.pool)?;
                Ok(Some(all.first().copied().unwrap_or(raw_name)))
            }
            4 => Ok(Some(self.quot_id)),
            1 => {
                // defnInfo: if safety != safe && all.length > 1 then all.headD name else name
                let (safety_byte, all_ptr) = {
                    let v = self.modules[cref.mod_idx].chain.read_ctor(cref.val_ptr)?;
                    (v.scalar_u8(0)?, v.obj(3)?)
                };
                let safety = decode_safety(safety_byte)?;
                if safety != DeclSafety::Safe {
                    let all =
                        self.modules[cref.mod_idx].decode_name_list(all_ptr, &mut self.pool)?;
                    if all.len() > 1 {
                        return Ok(Some(all[0]));
                    }
                }
                Ok(Some(raw_name))
            }
            0 | 2 | 3 => Ok(Some(raw_name)),
            other => Err(OleanError::Format(format!(
                "invalid ConstantInfo tag {}",
                other
            ))),
        }
    }

    #[inline]
    fn is_in_target_mod(&self, name_id: u32) -> bool {
        self.const2mod.get(&name_id) == Some(&self.target_mod_idx)
    }

    fn read_cval_ptrs(&self, cref: ConstRef) -> Result<(u64, u64, u64), OleanError> {
        let chain = &self.modules[cref.mod_idx].chain;
        let v = chain.read_ctor(cref.val_ptr)?;
        let cv = chain.read_ctor(v.obj(0)?)?;
        if cv.tag != 0 || cv.num_objs != 3 {
            return Err(OleanError::Format("corrupt ConstantVal".into()));
        }
        Ok((cv.obj(0)?, cv.obj(1)?, cv.obj(2)?))
    }

    /// Iteratively export `raw_name` and all its transitive dependencies in exact
    /// `lean_export_ir.lean::exportConst` order.
    fn export_const(&mut self, raw_name: u32) -> Result<(), OleanError> {
        let Some(root_leader) = self.resolve_leader(raw_name)? else {
            return Ok(());
        };
        if self.emitted_leaders.contains(&root_leader) {
            return Ok(());
        }

        enum Work {
            Start(u32),
            Emit(u32),
        }

        let mut stack: Vec<Work> = vec![Work::Start(root_leader)];
        while let Some(item) = stack.pop() {
            match item {
                Work::Start(leader) => {
                    if self.emitted_leaders.contains(&leader) || self.in_progress.contains(&leader)
                    {
                        continue;
                    }
                    let Some(&cref) = self.const_map.get(&leader) else {
                        return Err(OleanError::Format(format!(
                            "constant disappeared from env: {}",
                            self.pool.format_name(leader)
                        )));
                    };
                    self.in_progress.insert(leader);
                    stack.push(Work::Emit(leader));

                    let mut dep_names: Vec<u32> = Vec::new();
                    match cref.ci_tag {
                        0 => {
                            // axiomInfo
                            let (_, _, ty_ptr) = self.read_cval_ptrs(cref)?;
                            self.collect_expr_deps(cref.mod_idx, ty_ptr, &mut dep_names)?;
                        }
                        4 => {
                            // quotInfo
                            if !self.quot_emitted {
                                dep_names.push(self.eq_id);
                            }
                        }
                        2 => {
                            // thmInfo
                            let emit_full =
                                self.mode == ExportMode::Full || self.is_in_target_mod(leader);
                            let (_, _, ty_ptr) = self.read_cval_ptrs(cref)?;
                            self.collect_expr_deps(cref.mod_idx, ty_ptr, &mut dep_names)?;
                            if emit_full {
                                let val_ptr = self.modules[cref.mod_idx]
                                    .chain
                                    .read_ctor(cref.val_ptr)?
                                    .obj(1)?;
                                self.collect_expr_deps(cref.mod_idx, val_ptr, &mut dep_names)?;
                            }
                        }
                        3 => {
                            // opaqueInfo
                            let emit_full =
                                self.mode == ExportMode::Full || self.is_in_target_mod(leader);
                            let (_, _, ty_ptr) = self.read_cval_ptrs(cref)?;
                            self.collect_expr_deps(cref.mod_idx, ty_ptr, &mut dep_names)?;
                            if emit_full {
                                let val_ptr = self.modules[cref.mod_idx]
                                    .chain
                                    .read_ctor(cref.val_ptr)?
                                    .obj(1)?;
                                self.collect_expr_deps(cref.mod_idx, val_ptr, &mut dep_names)?;
                            }
                        }
                        1 => {
                            // defnInfo
                            let (safety_byte, all_ptr, val_expr_ptr) = {
                                let v = self.modules[cref.mod_idx].chain.read_ctor(cref.val_ptr)?;
                                (v.scalar_u8(0)?, v.obj(3)?, v.obj(1)?)
                            };
                            let safety = decode_safety(safety_byte)?;
                            if safety != DeclSafety::Safe {
                                let all = self.modules[cref.mod_idx]
                                    .decode_name_list(all_ptr, &mut self.pool)?;
                                let all_names = if all.is_empty() { vec![leader] } else { all };
                                for n in all_names {
                                    let Some(&dref) = self.const_map.get(&n) else {
                                        return Err(OleanError::Format(format!(
                                            "mutual def member missing: {}",
                                            self.pool.format_name(n)
                                        )));
                                    };
                                    if dref.ci_tag != 1 {
                                        return Err(OleanError::Format(format!(
                                            "mutual def member is not defnInfo: {}",
                                            self.pool.format_name(n)
                                        )));
                                    }
                                    let (_, _, ty_ptr) = self.read_cval_ptrs(dref)?;
                                    let dval_ptr = self.modules[dref.mod_idx]
                                        .chain
                                        .read_ctor(dref.val_ptr)?
                                        .obj(1)?;
                                    self.collect_expr_deps(dref.mod_idx, ty_ptr, &mut dep_names)?;
                                    self.collect_expr_deps(
                                        dref.mod_idx,
                                        dval_ptr,
                                        &mut dep_names,
                                    )?;
                                }
                            } else {
                                let (_, _, ty_ptr) = self.read_cval_ptrs(cref)?;
                                self.collect_expr_deps(cref.mod_idx, ty_ptr, &mut dep_names)?;
                                self.collect_expr_deps(
                                    cref.mod_idx,
                                    val_expr_ptr,
                                    &mut dep_names,
                                )?;
                            }
                        }
                        5 => {
                            // inductInfo
                            let all_ptr = self.modules[cref.mod_idx]
                                .chain
                                .read_ctor(cref.val_ptr)?
                                .obj(3)?;
                            let all = self.modules[cref.mod_idx]
                                .decode_name_list(all_ptr, &mut self.pool)?;
                            let all_names = if all.is_empty() { vec![leader] } else { all };
                            for n in all_names {
                                let Some(&iref) = self.const_map.get(&n) else {
                                    return Err(OleanError::Format(format!(
                                        "mutual inductive member missing: {}",
                                        self.pool.format_name(n)
                                    )));
                                };
                                if iref.ci_tag != 5 {
                                    return Err(OleanError::Format(format!(
                                        "mutual inductive member is not inductInfo: {}",
                                        self.pool.format_name(n)
                                    )));
                                }
                                let (_, _, ity_ptr) = self.read_cval_ptrs(iref)?;
                                self.collect_expr_deps(iref.mod_idx, ity_ptr, &mut dep_names)?;
                                let ctors_ptr = self.modules[iref.mod_idx]
                                    .chain
                                    .read_ctor(iref.val_ptr)?
                                    .obj(4)?;
                                let ctors = self.modules[iref.mod_idx]
                                    .decode_name_list(ctors_ptr, &mut self.pool)?;
                                for cn in ctors {
                                    let Some(&ctor_ref) = self.const_map.get(&cn) else {
                                        return Err(OleanError::Format(format!(
                                            "constructor missing: {}",
                                            self.pool.format_name(cn)
                                        )));
                                    };
                                    if ctor_ref.ci_tag != 6 {
                                        return Err(OleanError::Format(format!(
                                            "constructor is not ctorInfo: {}",
                                            self.pool.format_name(cn)
                                        )));
                                    }
                                    let (_, _, cty_ptr) = self.read_cval_ptrs(ctor_ref)?;
                                    self.collect_expr_deps(
                                        ctor_ref.mod_idx,
                                        cty_ptr,
                                        &mut dep_names,
                                    )?;
                                }
                            }
                        }
                        6 | 7 => {}
                        other => {
                            return Err(OleanError::Format(format!(
                                "invalid ConstantInfo tag {}",
                                other
                            )));
                        }
                    }

                    // Resolve each dep to its leader and push in reverse so first dep runs first!
                    let mut dep_leaders: Vec<u32> = Vec::with_capacity(dep_names.len());
                    for d in dep_names {
                        if let Some(dl) = self.resolve_leader(d)? {
                            if dl != leader {
                                dep_leaders.push(dl);
                            }
                        }
                    }
                    for dl in dep_leaders.into_iter().rev() {
                        stack.push(Work::Start(dl));
                    }
                }
                Work::Emit(leader) => {
                    let cref = self.const_map[&leader];
                    match cref.ci_tag {
                        0 => {
                            let (nm_ptr, lps_ptr, ty_ptr) = self.read_cval_ptrs(cref)?;
                            let is_unsafe = self.modules[cref.mod_idx]
                                .chain
                                .read_ctor(cref.val_ptr)?
                                .scalar_u8(0)?
                                != 0;
                            let nm =
                                self.modules[cref.mod_idx].decode_name(nm_ptr, &mut self.pool)?;
                            let lparams = self.modules[cref.mod_idx]
                                .decode_name_list(lps_ptr, &mut self.pool)?;
                            let ty = self.decode_expr(cref.mod_idx, ty_ptr)?;
                            self.decls.push(DeclNode::Axiom {
                                name: nm,
                                lparams,
                                ty,
                                is_unsafe,
                            });
                            self.emitted_leaders.insert(leader);
                        }
                        4 => {
                            if !self.quot_emitted {
                                self.decls.push(DeclNode::Quot);
                                self.quot_emitted = true;
                            }
                            self.emitted_leaders.insert(leader);
                        }
                        2 => {
                            let emit_full =
                                self.mode == ExportMode::Full || self.is_in_target_mod(leader);
                            let (nm_ptr, lps_ptr, ty_ptr) = self.read_cval_ptrs(cref)?;
                            let nm =
                                self.modules[cref.mod_idx].decode_name(nm_ptr, &mut self.pool)?;
                            let lparams = self.modules[cref.mod_idx]
                                .decode_name_list(lps_ptr, &mut self.pool)?;
                            let ty = self.decode_expr(cref.mod_idx, ty_ptr)?;
                            if emit_full {
                                let val_ptr = self.modules[cref.mod_idx]
                                    .chain
                                    .read_ctor(cref.val_ptr)?
                                    .obj(1)?;
                                let val = self.decode_expr(cref.mod_idx, val_ptr)?;
                                self.decls.push(DeclNode::Thm {
                                    name: nm,
                                    lparams,
                                    ty,
                                    val,
                                });
                            } else {
                                self.decls.push(DeclNode::Axiom {
                                    name: nm,
                                    lparams,
                                    ty,
                                    is_unsafe: false,
                                });
                            }
                            self.emitted_leaders.insert(leader);
                        }
                        3 => {
                            let emit_full =
                                self.mode == ExportMode::Full || self.is_in_target_mod(leader);
                            let (nm_ptr, lps_ptr, ty_ptr) = self.read_cval_ptrs(cref)?;
                            let (val_ptr, is_unsafe) = {
                                let v = self.modules[cref.mod_idx].chain.read_ctor(cref.val_ptr)?;
                                (v.obj(1)?, v.scalar_u8(0)? != 0)
                            };
                            let nm =
                                self.modules[cref.mod_idx].decode_name(nm_ptr, &mut self.pool)?;
                            let lparams = self.modules[cref.mod_idx]
                                .decode_name_list(lps_ptr, &mut self.pool)?;
                            let ty = self.decode_expr(cref.mod_idx, ty_ptr)?;
                            if emit_full {
                                let val = self.decode_expr(cref.mod_idx, val_ptr)?;
                                self.decls.push(DeclNode::Opaque {
                                    name: nm,
                                    lparams,
                                    ty,
                                    val,
                                    is_unsafe,
                                });
                            } else {
                                self.decls.push(DeclNode::Axiom {
                                    name: nm,
                                    lparams,
                                    ty,
                                    is_unsafe,
                                });
                            }
                            self.emitted_leaders.insert(leader);
                        }
                        1 => {
                            let (safety_byte, all_ptr) = {
                                let v = self.modules[cref.mod_idx].chain.read_ctor(cref.val_ptr)?;
                                (v.scalar_u8(0)?, v.obj(3)?)
                            };
                            let safety = decode_safety(safety_byte)?;
                            if safety != DeclSafety::Safe {
                                let all = self.modules[cref.mod_idx]
                                    .decode_name_list(all_ptr, &mut self.pool)?;
                                let all_names = if all.is_empty() { vec![leader] } else { all };
                                let mut items = Vec::with_capacity(all_names.len());
                                for n in all_names {
                                    let dref = self.const_map[&n];
                                    let (nm_ptr, lps_ptr, ty_ptr) = self.read_cval_ptrs(dref)?;
                                    let (val_ptr, hints_ptr, d_safety_byte) = {
                                        let v = self.modules[dref.mod_idx]
                                            .chain
                                            .read_ctor(dref.val_ptr)?;
                                        (v.obj(1)?, v.obj(2)?, v.scalar_u8(0)?)
                                    };
                                    let hints =
                                        decode_hints(&self.modules[dref.mod_idx].chain, hints_ptr)?;
                                    let d_safety = decode_safety(d_safety_byte)?;
                                    let nm = self.modules[dref.mod_idx]
                                        .decode_name(nm_ptr, &mut self.pool)?;
                                    let lparams = self.modules[dref.mod_idx]
                                        .decode_name_list(lps_ptr, &mut self.pool)?;
                                    let ty = self.decode_expr(dref.mod_idx, ty_ptr)?;
                                    let val = self.decode_expr(dref.mod_idx, val_ptr)?;
                                    items.push(MutDefItemNode {
                                        name: nm,
                                        lparams,
                                        ty,
                                        val,
                                        hints,
                                        safety: d_safety,
                                    });
                                }
                                self.decls.push(DeclNode::MutualDef { items });
                            } else {
                                let (nm_ptr, lps_ptr, ty_ptr) = self.read_cval_ptrs(cref)?;
                                let (val_ptr, hints_ptr) = {
                                    let v =
                                        self.modules[cref.mod_idx].chain.read_ctor(cref.val_ptr)?;
                                    (v.obj(1)?, v.obj(2)?)
                                };
                                let hints =
                                    decode_hints(&self.modules[cref.mod_idx].chain, hints_ptr)?;
                                let nm = self.modules[cref.mod_idx]
                                    .decode_name(nm_ptr, &mut self.pool)?;
                                let lparams = self.modules[cref.mod_idx]
                                    .decode_name_list(lps_ptr, &mut self.pool)?;
                                let ty = self.decode_expr(cref.mod_idx, ty_ptr)?;
                                let val = self.decode_expr(cref.mod_idx, val_ptr)?;
                                self.decls.push(DeclNode::Def {
                                    name: nm,
                                    lparams,
                                    ty,
                                    val,
                                    hints,
                                    safety,
                                });
                            }
                            self.emitted_leaders.insert(leader);
                        }
                        5 => {
                            let (_, iv_lps_ptr, _) = self.read_cval_ptrs(cref)?;
                            let (num_params_ptr, all_ptr, is_unsafe) = {
                                let v = self.modules[cref.mod_idx].chain.read_ctor(cref.val_ptr)?;
                                (v.obj(1)?, v.obj(3)?, v.scalar_u8(1)? != 0)
                            };
                            let num_params_u64 = self.modules[cref.mod_idx]
                                .chain
                                .read_nat_u64(num_params_ptr)?;
                            let num_params = u32::try_from(num_params_u64).map_err(|_| {
                                OleanError::Format("InductiveVal.numParams exceeds u32".into())
                            })?;
                            let lparams = self.modules[cref.mod_idx]
                                .decode_name_list(iv_lps_ptr, &mut self.pool)?;
                            let all = self.modules[cref.mod_idx]
                                .decode_name_list(all_ptr, &mut self.pool)?;
                            let all_names = if all.is_empty() { vec![leader] } else { all };

                            let mut ir_types = Vec::with_capacity(all_names.len());
                            for n in all_names {
                                let iref = self.const_map[&n];
                                let (inm_ptr, _, ity_ptr) = self.read_cval_ptrs(iref)?;
                                let ctors_ptr = self.modules[iref.mod_idx]
                                    .chain
                                    .read_ctor(iref.val_ptr)?
                                    .obj(4)?;
                                let inm = self.modules[iref.mod_idx]
                                    .decode_name(inm_ptr, &mut self.pool)?;
                                let ity = self.decode_expr(iref.mod_idx, ity_ptr)?;
                                let ctor_names = self.modules[iref.mod_idx]
                                    .decode_name_list(ctors_ptr, &mut self.pool)?;
                                let mut ir_ctors = Vec::with_capacity(ctor_names.len());
                                for cn in ctor_names {
                                    let ctor_ref = self.const_map[&cn];
                                    let (cnm_ptr, _, cty_ptr) = self.read_cval_ptrs(ctor_ref)?;
                                    let cnm = self.modules[ctor_ref.mod_idx]
                                        .decode_name(cnm_ptr, &mut self.pool)?;
                                    let cty = self.decode_expr(ctor_ref.mod_idx, cty_ptr)?;
                                    ir_ctors.push(IndCtorNode { name: cnm, ty: cty });
                                }
                                ir_types.push(IndTypeNode {
                                    name: inm,
                                    ty: ity,
                                    ctors: ir_ctors,
                                });
                            }
                            self.decls.push(DeclNode::Induct {
                                lparams,
                                num_params,
                                is_unsafe,
                                types: ir_types,
                            });
                            self.emitted_leaders.insert(leader);
                        }
                        6 | 7 => {}
                        _ => {}
                    }
                    self.in_progress.remove(&leader);
                }
            }
        }
        Ok(())
    }
}

/// Check `subsumesInfo(new_ref, prev_ref)` matching Lean 4 `Environment.lean::finalizeImport`.
/// When `new_ref` is a `thmInfo` and `prev_ref` is an `axiomInfo` or `thmInfo` for the same
/// constant name, `thmInfo` subsumes the weaker `axiomInfo` (or earlier duplicate theorem).
fn should_replace_const(
    modules: &mut [LoadedModule],
    pool: &mut NamePool,
    cname: u32,
    new_ref: ConstRef,
    prev_ref: ConstRef,
) -> Result<bool, OleanError> {
    if new_ref.ci_tag != 2 {
        return Ok(false);
    }
    match prev_ref.ci_tag {
        0 => {
            // thmInfo subsumes safe axiomInfo when thm.all == [cname] and levelParams match.
            let prev_unsafe = modules[prev_ref.mod_idx]
                .chain
                .read_ctor(prev_ref.val_ptr)?
                .scalar_u8(0)?
                != 0;
            if prev_unsafe {
                return Ok(false);
            }
            let new_all_ptr = modules[new_ref.mod_idx]
                .chain
                .read_ctor(new_ref.val_ptr)?
                .obj(2)?;
            let new_all = modules[new_ref.mod_idx].decode_name_list(new_all_ptr, pool)?;
            if new_all.len() != 1 || new_all[0] != cname {
                return Ok(false);
            }
            let new_lps_ptr = modules[new_ref.mod_idx]
                .chain
                .read_ctor(
                    modules[new_ref.mod_idx]
                        .chain
                        .read_ctor(new_ref.val_ptr)?
                        .obj(0)?,
                )?
                .obj(1)?;
            let prev_lps_ptr = modules[prev_ref.mod_idx]
                .chain
                .read_ctor(
                    modules[prev_ref.mod_idx]
                        .chain
                        .read_ctor(prev_ref.val_ptr)?
                        .obj(0)?,
                )?
                .obj(1)?;
            let new_lps = modules[new_ref.mod_idx].decode_name_list(new_lps_ptr, pool)?;
            let prev_lps = modules[prev_ref.mod_idx].decode_name_list(prev_lps_ptr, pool)?;
            Ok(new_lps == prev_lps)
        }
        2 => {
            // thmInfo subsumes thmInfo when `all` and `levelParams` match.
            let new_all_ptr = modules[new_ref.mod_idx]
                .chain
                .read_ctor(new_ref.val_ptr)?
                .obj(2)?;
            let prev_all_ptr = modules[prev_ref.mod_idx]
                .chain
                .read_ctor(prev_ref.val_ptr)?
                .obj(2)?;
            let new_all = modules[new_ref.mod_idx].decode_name_list(new_all_ptr, pool)?;
            let prev_all = modules[prev_ref.mod_idx].decode_name_list(prev_all_ptr, pool)?;
            Ok(new_all == prev_all)
        }
        _ => Ok(false),
    }
}

/// Export a compiled Lean 4 module (and its transitive `.olean` imports) via read-only `mmap`
/// into canonical `lamb_lean_ir_v1` binary `.lkir` (and optional canonical JSON).
pub fn export_module_impl(
    module: &str,
    search_paths: &[&Path],
    mode: ExportMode,
    want_json: bool,
) -> Result<ExportResult, OleanError> {
    let mut pool = NamePool::new();
    let target_mod_name = pool.intern_dotted(module)?;

    // Pre-intern well-known constant names before export.
    let nat_id = pool.intern_dotted("Nat")?;
    let str_dep_ids = [
        pool.intern_dotted("String")?,
        pool.intern_dotted("String.ofList")?,
        pool.intern_dotted("String.mk")?,
        pool.intern_dotted("Char.ofNat")?,
    ];
    let eq_id = pool.intern_dotted("Eq")?;
    let quot_id = pool.intern_dotted("Quot")?;

    // 1. Transitive postorder DFS import loading (exact Lean `importModulesCore` order).
    let mut modules: Vec<LoadedModule> = Vec::new();
    let mut loaded_map: HashMap<u32, usize> = HashMap::new();
    let mut in_progress: HashSet<u32> = HashSet::new();
    let mut prefix_cache: HashMap<OsString, Vec<usize>> = HashMap::new();

    enum ImportFrame {
        Enter(u32),
        Finish(u32, LoadedModule),
    }
    let mut import_stack: Vec<ImportFrame> = vec![ImportFrame::Enter(target_mod_name)];
    while let Some(frame) = import_stack.pop() {
        match frame {
            ImportFrame::Enter(mod_nm) => {
                if loaded_map.contains_key(&mod_nm) {
                    continue;
                }
                if !in_progress.insert(mod_nm) {
                    return Err(OleanError::Format(format!(
                        "cyclic module import involving '{}'",
                        pool.format_name(mod_nm)
                    )));
                }
                let rel = pool.module_rel_path(mod_nm)?;
                let path = find_olean_file(&rel, search_paths, &mut prefix_cache)?;
                let loaded = LoadedModule::load_from_path(&path, &mut pool)?;
                let imps = loaded.imports.clone();
                import_stack.push(ImportFrame::Finish(mod_nm, loaded));
                for imp in imps.into_iter().rev() {
                    if !loaded_map.contains_key(&imp) {
                        import_stack.push(ImportFrame::Enter(imp));
                    }
                }
            }
            ImportFrame::Finish(mod_nm, loaded) => {
                in_progress.remove(&mod_nm);
                let idx = modules.len();
                modules.push(loaded);
                loaded_map.insert(mod_nm, idx);
            }
        }
    }

    let target_mod_idx = *loaded_map
        .get(&target_mod_name)
        .ok_or_else(|| OleanError::Format("target module missing after import".into()))?;
    let lean_version = modules[target_mod_idx].chain.lean_version().to_string();

    // 2. Build `const_map` and `const2mod` in exact `finalizeImport` postorder.
    let mut const_map: HashMap<u32, ConstRef> = HashMap::new();
    let mut const2mod: HashMap<u32, usize> = HashMap::new();
    for mod_idx in 0..modules.len() {
        let count = modules[mod_idx].const_names.len();
        for i in 0..count {
            let cname = modules[mod_idx].const_names[i];
            let cptr = modules[mod_idx].const_ptrs[i];
            let (ci_tag, val_ptr) = {
                let ctor = modules[mod_idx].chain.read_ctor(cptr)?;
                if ctor.tag > 7 || ctor.num_objs != 1 {
                    return Err(OleanError::Format(format!(
                        "corrupt ConstantInfo at 0x{:x}: tag={} objs={}",
                        cptr, ctor.tag, ctor.num_objs
                    )));
                }
                (ctor.tag, ctor.obj(0)?)
            };
            let cref = ConstRef {
                mod_idx,
                ci_tag,
                val_ptr,
            };
            const2mod.entry(cname).or_insert(mod_idx);
            if let Some(&prev) = const_map.get(&cname) {
                if should_replace_const(&mut modules, &mut pool, cname, cref, prev)? {
                    const_map.insert(cname, cref);
                }
            } else {
                const_map.insert(cname, cref);
            }
        }
    }

    // 3. Export every constant declared in the target module in exact `modData.constNames` order.
    let target_const_names = modules[target_mod_idx].const_names.clone();
    let mut level_intern = HashMap::new();
    level_intern.insert(LevelNode::Zero, 0);

    let mut exporter = EnvExporter {
        pool,
        modules,
        const_map,
        const2mod,
        target_mod_idx,
        mode,
        nat_id,
        str_dep_ids,
        eq_id,
        quot_id,
        levels: vec![LevelNode::Zero],
        level_intern,
        exprs: Vec::new(),
        expr_intern: HashMap::new(),
        decls: Vec::new(),
        emitted_leaders: HashSet::new(),
        in_progress: HashSet::new(),
        quot_emitted: false,
    };

    for cname in target_const_names {
        exporter.export_const(cname)?;
    }

    let modules_loaded = exporter.modules.len();
    let raw_doc = IrDoc {
        names: exporter.pool.names,
        levels: exporter.levels,
        exprs: exporter.exprs,
        decls: exporter.decls,
    };

    // 4. Canonicalize (bottom-up postorder + alpha-normalization) and pack to .lkir!
    let (canon_doc, lkir_bytes) = canonicalize_doc(&raw_doc)?;
    let ir_sha256 = sha256_hex_string(&lkir_bytes);
    let decls_exported = canon_doc.decls.len();
    let canon_json = if want_json {
        Some(emit_canonical_json(&canon_doc))
    } else {
        None
    };

    Ok(ExportResult {
        lkir_bytes,
        canon_json,
        ir_sha256,
        modules_loaded,
        decls_exported,
        lean_version,
    })
}

/// Parse and decode a single in-memory `.olean` buffer (validating header, `ModuleData`,
/// all names, levels, and expressions). Used for strict adversarial & unit testing.
pub fn parse_single_module_bytes(bytes: Vec<u8>) -> Result<ExportResult, OleanError> {
    let reg = CompactedRegion::from_bytes(bytes)?;
    let chain = RegionChain::new(reg);
    let lean_version = chain.lean_version().to_string();
    let mut pool = NamePool::new();
    let nat_id = pool.intern_dotted("Nat")?;
    let str_dep_ids = [
        pool.intern_dotted("String")?,
        pool.intern_dotted("String.ofList")?,
        pool.intern_dotted("String.mk")?,
        pool.intern_dotted("Char.ofNat")?,
    ];
    let eq_id = pool.intern_dotted("Eq")?;
    let quot_id = pool.intern_dotted("Quot")?;

    let loaded = LoadedModule::from_chain(chain, &mut pool)?;
    let target_const_names = loaded.const_names.clone();
    let mut const_map = HashMap::new();
    let mut const2mod = HashMap::new();
    for i in 0..loaded.const_names.len() {
        let cname = loaded.const_names[i];
        let cptr = loaded.const_ptrs[i];
        let ctor = loaded.chain.read_ctor(cptr)?;
        if ctor.tag > 7 || ctor.num_objs != 1 {
            return Err(OleanError::Format(format!(
                "corrupt ConstantInfo at 0x{:x}",
                cptr
            )));
        }
        const2mod.entry(cname).or_insert(0usize);
        const_map.insert(
            cname,
            ConstRef {
                mod_idx: 0,
                ci_tag: ctor.tag,
                val_ptr: ctor.obj(0)?,
            },
        );
    }

    let mut level_intern = HashMap::new();
    level_intern.insert(LevelNode::Zero, 0);
    let mut exporter = EnvExporter {
        pool,
        modules: vec![loaded],
        const_map,
        const2mod,
        target_mod_idx: 0,
        mode: ExportMode::Full,
        nat_id,
        str_dep_ids,
        eq_id,
        quot_id,
        levels: vec![LevelNode::Zero],
        level_intern,
        exprs: Vec::new(),
        expr_intern: HashMap::new(),
        decls: Vec::new(),
        emitted_leaders: HashSet::new(),
        in_progress: HashSet::new(),
        quot_emitted: false,
    };

    for cname in target_const_names {
        exporter.export_const(cname)?;
    }
    let raw_doc = IrDoc {
        names: exporter.pool.names,
        levels: exporter.levels,
        exprs: exporter.exprs,
        decls: exporter.decls,
    };
    let (canon_doc, lkir_bytes) = canonicalize_doc(&raw_doc)?;
    let ir_sha256 = sha256_hex_string(&lkir_bytes);
    let decls_exported = canon_doc.decls.len();
    Ok(ExportResult {
        lkir_bytes,
        canon_json: Some(emit_canonical_json(&canon_doc)),
        ir_sha256,
        modules_loaded: 1,
        decls_exported,
        lean_version,
    })
}
