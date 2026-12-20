//! A reusable environment is checked without *any* of the mutable bindings.
//! Immutable declarations are admitted in their original dependency order.
//! A request extends a private copy of that environment and rechecks the
//! entire suspended set. No cached result is looked up by text or by digest.
use super::*;
use ir::{DeclSafety, IrView, RedHints};
use lamb_olean_adapter::{DeclNode, ExprNode, NameNode};
use std::collections::{HashMap, HashSet};

// Protect the complete set of primitive and auxiliary names known to this
// build even if a particular module did not need the optional rules.
#[cfg(not(feature = "daemon-compat-435"))]
use super::prelude::protected;
#[cfg(feature = "daemon-compat-435")]
use super::prelude435::protected;

/// This digest covers only the canonical declarations in the transmitted
/// change (and any newly admitted, self-contained support definitions).
#[derive(Debug)]
pub struct DeltaCheck {
    pub rechecked: Vec<String>,
    pub reused_decls: usize,
    pub outcome: CheckOutcome,
    pub changed: String,
    pub delta_ir_sha256: String,
    pub changed_ir_sha256: String,
    pub delta_bytes: usize,
    pub new_imports: Vec<String>,
    pub kernel_check_ns: u128,
}

pub struct Resident {
    base: IrView<'static>,
    storage: Vec<u32>,
    // Only simple, unambiguous string-segment names can be requested.
    by_name: HashMap<String, usize>,
    candidates: HashMap<usize, Site>,
    base_ir_sha256: String,
    used_axioms: Vec<String>,
}

struct Site {
    image: vm::Image,
    deferred: Vec<usize>,
    rechecked: Vec<String>,
    signature: IrDoc,
    references: References,
}

// Use exact name paths for dependency comparisons. Dotted display strings
// alone conflate numeric segments and quoted identifiers.
type Key = Vec<NameNode>;
#[derive(Default, PartialEq, Eq)]
struct References {
    names: HashSet<Key>,
    nat: bool,
    string: bool,
}

fn key(doc: &IrDoc, mut i: u32) -> Key {
    let mut path = Vec::new();
    while i > 0 {
        match &doc.names[i as usize] {
            NameNode::Str { p, s } => {
                path.push(NameNode::Str { p: 0, s: s.clone() });
                i = *p;
            }
            NameNode::Num { p, n } => {
                path.push(NameNode::Num { p: 0, n: *n });
                i = *p;
            }
            NameNode::Anon => break,
        }
    }
    path
}

fn plain_name(v: &IrView<'_>, mut i: u32) -> Option<String> {
    let text = display_name(v, i);
    while i > 0 {
        match &v.doc.names[i as usize] {
            NameNode::Str { p, s } if !s.contains('.') => i = *p,
            _ => return None,
        }
    }
    Some(text)
}

fn simple(d: &DeclNode) -> Option<u32> {
    match d {
        DeclNode::Def {
            name,
            safety: DeclSafety::Safe,
            ..
        }
        | DeclNode::Thm { name, .. } => Some(*name),
        _ => None,
    }
}

fn signature(doc: &IrDoc, decl: &DeclNode) -> IrDoc {
    let mut d = decl.clone();
    match &mut d {
        DeclNode::Def { ty, val, hints, .. } => {
            *val = *ty;
            if matches!(hints, RedHints::Regular(_)) {
                *hints = RedHints::Regular(0);
            }
        }
        DeclNode::Thm { ty, val, .. } => *val = *ty,
        _ => unreachable!("only simple declarations have sites"),
    }
    canon::project(doc, &[d])
}

fn roots(d: &DeclNode, work: &mut Vec<u32>) {
    match d {
        DeclNode::Axiom { ty, .. } => work.push(*ty),
        DeclNode::Def { ty, val, .. }
        | DeclNode::Thm { ty, val, .. }
        | DeclNode::Opaque { ty, val, .. } => work.extend([*ty, *val]),
        DeclNode::Induct { types, .. } => {
            for ty in types {
                work.push(ty.ty);
                work.extend(ty.ctors.iter().map(|c| c.ty));
            }
        }
        DeclNode::MutualDef { items } => {
            for item in items {
                work.extend([item.ty, item.val]);
            }
        }
        DeclNode::Quot => {}
    }
}

fn walk(
    doc: &IrDoc,
    work: &mut Vec<u32>,
    seen: &mut [usize],
    generation: usize,
    mut visit: impl FnMut(&ExprNode),
) {
    while let Some(i) = work.pop() {
        let index = i as usize;
        if seen[index] == generation {
            continue;
        }
        seen[index] = generation;
        let e = &doc.exprs[index];
        visit(e);
        match e {
            ExprNode::App { fn_idx, arg_idx } => work.extend([*fn_idx, *arg_idx]),
            ExprNode::Lam { ty, body, .. } | ExprNode::Forall { ty, body, .. } => {
                work.extend([*ty, *body])
            }
            ExprNode::Let { ty, val, body, .. } => work.extend([*ty, *val, *body]),
            ExprNode::Proj { s, .. } => work.push(*s),
            _ => {}
        }
    }
}

fn references(doc: &IrDoc, d: &DeclNode) -> References {
    let mut refs = References::default();
    let mut work = Vec::new();
    roots(d, &mut work);
    walk(
        doc,
        &mut work,
        &mut vec![0; doc.exprs.len()],
        1,
        |e| match e {
            ExprNode::Const { name, .. } | ExprNode::Proj { sname: name, .. } => {
                refs.names.insert(key(doc, *name));
            }
            ExprNode::LitNat(_) => refs.nat = true,
            ExprNode::LitStr(_) => refs.string = true,
            _ => {}
        },
    );
    refs
}

impl Resident {
    /// Only reuse wire IDs from an exact, fully validated projection of
    /// the same declaration in the slice which provided this environment.
    pub fn matches_site(&self, name: &str, doc: &IrDoc) -> bool {
        let Some(&index) = self.by_name.get(name) else {
            return false;
        };
        self.candidates.contains_key(&index)
            && doc.decls.len() == 1
            && IrView::new(Cow::Borrowed(doc)).is_some()
            && canon::canonical(doc)
                == canon::project(&self.base.doc, &self.base.doc.decls[index..=index])
    }

    pub fn base_ir_sha256(&self) -> &str {
        &self.base_ir_sha256
    }
    pub fn used_axioms(&self) -> &[String] {
        &self.used_axioms
    }

    pub(super) fn new(
        base: IrView<'static>,
        report: &ModuleCheck,
        candidates: &[String],
        config: CheckConfig,
    ) -> Option<Self> {
        if !report.outcome.accepted
            || report.outcome.has_sorry_ax
            || candidates.is_empty()
            || report.outcome.decls_checked as usize != base.decls.len()
        {
            return None;
        }
        let protected = protected(&base);
        let mut by_name = HashMap::new();
        let mut sites = HashMap::new();
        let mut owner = vec![None; base.doc.names.len()];
        let mut dependents = vec![Vec::new(); base.decls.len()];
        let mut seen = vec![0; base.doc.exprs.len()];
        let mut work = Vec::new();
        // A successfully checked slice is in dependency order. Include
        // references from types, proofs, values and constructors. Literal
        // dependencies are protected prelude symbols. A cone reaching a
        // mutual block, inductive or primitive is never eligible for replay.
        for (i, d) in base.doc.decls.iter().enumerate() {
            roots(d, &mut work);
            walk(&base.doc, &mut work, &mut seen, i + 1, |e| {
                if let ExprNode::Const { name, .. } | ExprNode::Proj { sname: name, .. } = e {
                    if let Some(source) = owner[*name as usize] {
                        let edges: &mut Vec<usize> = &mut dependents[source];
                        if edges.last() != Some(&i) {
                            edges.push(i);
                        }
                    }
                }
            });
            if let Some(name) = simple(d) {
                owner[name as usize] = Some(i);
                if let Some(text) = plain_name(&base, name) {
                    if by_name.insert(text, i).is_some() {
                        return None;
                    }
                }
            }
        }
        let mut storage = vec![0; report.outcome.arena_words_budget as usize];
        // Every site gets its own independently checked complement. Bound
        // warm-up footprint and decline further sites rather than retaining
        // a version of any declaration which a replay could replace.
        let mut bytes = 0usize;
        for candidate in candidates {
            if sites.len() >= 16 || bytes >= 64 * 1024 * 1024 {
                break;
            }
            let Some(&edit) = by_name.get(candidate) else {
                continue;
            };
            if sites.contains_key(&edit) {
                continue;
            }
            let mut skip = vec![false; base.decls.len()];
            skip[edit] = true;
            let mut deferred = Vec::new();
            let mut rechecked = Vec::new();
            let mut eligible = true;
            for i in edit..base.decls.len() {
                if !skip[i] {
                    continue;
                }
                let Some(name) = simple(&base.doc.decls[i]) else {
                    eligible = false;
                    break;
                };
                if protected[name as usize] || deferred.len() >= 128 {
                    eligible = false;
                    break;
                }
                deferred.push(i);
                rechecked.push(display_name(&base, name));
                for &j in &dependents[i] {
                    skip[j] = true;
                }
            }
            if !eligible {
                continue;
            }
            let Ok((image, used)) = decls::independent(&base, &mut storage, config, &skip) else {
                continue;
            };
            bytes = bytes.saturating_add(used);
            let declaration = &base.doc.decls[edit];
            sites.insert(
                edit,
                Site {
                    signature: signature(&base.doc, declaration),
                    references: references(&base.doc, declaration),
                    image,
                    deferred,
                    rechecked,
                },
            );
        }
        if sites.is_empty() {
            return None;
        }
        Some(Self {
            base,
            storage,
            by_name,
            candidates: sites,
            base_ir_sha256: report.ir_sha256.clone(),
            used_axioms: report.used_axioms.clone(),
        })
    }

    /// Validate and check a fresh, closed DAG. A declined replay, including
    /// kernel rejection, requires an ordinary full frontend and kernel check.
    /// The caller must maintain the exact worker/import identity of the seed.
    pub fn replay(&mut self, doc: IrDoc) -> Option<DeltaCheck> {
        let started = Instant::now();
        // Check every edge, index, literal and closed root before permitting
        // the adapter's postorder canonicalizer to traverse the wire graph.
        let wire = validated(doc).ok()?;
        let (target, imports) = wire.doc.decls.split_last()?;
        if imports.len() > 8 {
            return None;
        }
        let target_name = simple(target)?;
        let changed = plain_name(&wire, target_name)?;
        let edit = *self.by_name.get(&changed)?;
        let site = self.candidates.get(&edit)?;
        if signature(&wire.doc, target) != site.signature {
            return None;
        }
        let mut dependencies = references(&wire.doc, target);
        let protected = protected(&wire);
        let mut extra = Vec::new();
        let mut new_imports = Vec::new();
        for d in imports {
            let DeclNode::Def {
                name,
                safety: DeclSafety::Safe,
                ..
            } = d
            else {
                return None;
            };
            // Only closed, dependency-free additions are supported. New
            // axioms, implicit literal roots and primitive overrides need a
            // complete slice and its corresponding prelude checks.
            let identity = key(&wire.doc, *name);
            if protected[*name as usize]
                || !dependencies.names.remove(&identity)
                || references(&wire.doc, d) != References::default()
            {
                return None;
            }
            let label = plain_name(&wire, *name)?;
            if let Some(&i) = self.by_name.get(&label) {
                if site.deferred.contains(&i)
                    || canon::project(&self.base.doc, &self.base.doc.decls[i..=i])
                        != canon::project(&wire.doc, std::slice::from_ref(d))
                {
                    return None;
                }
            } else {
                extra.push(d.clone());
                new_imports.push(label);
            }
        }
        if dependencies != site.references {
            return None;
        }
        let changed_ir = validated(canon::project(&wire.doc, std::slice::from_ref(target))).ok()?;
        let (changed_ir_sha256, changed_bytes) = digest::canonical(&changed_ir).ok()?;
        let (delta, delta_ir_sha256, delta_bytes) = if extra.is_empty() {
            (changed_ir, changed_ir_sha256.clone(), changed_bytes)
        } else {
            extra.push(target.clone());
            let delta = validated(canon::project(&wire.doc, &extra)).ok()?;
            let (sha, len) = digest::canonical(&delta).ok()?;
            (delta, sha, len)
        };
        let state = (site.image)(&mut self.storage).ok()?;
        let outcome = decls::replay(state, &self.base, &delta, &site.deferred, edit).ok()?;
        Some(DeltaCheck {
            rechecked: site.rechecked.clone(),
            reused_decls: self.base.decls.len() - site.deferred.len(),
            outcome,
            changed,
            changed_ir_sha256,
            delta_ir_sha256,
            delta_bytes,
            new_imports,
            kernel_check_ns: started.elapsed().as_nanos(),
        })
    }
}

/// Warm the resident checker only from an accepted, complete slice. The
/// whole-report contract is independent of whether a reusable image exists.
pub fn seed_module(
    module: &str,
    paths: &[&Path],
    budget: u32,
    config: CheckConfig,
    candidates: &[String],
) -> Result<(ModuleCheck, Option<Resident>), OleanError> {
    let (report, base, _) = load_and_check(module, paths, ExportMode::Slice, budget, config, None)?;
    let resident = Resident::new(base, &report, candidates, config);
    Ok((report, resident))
}

/// Explicitly opted-in daemon compatibility for the official 4.35.0 build.
/// All mapped modules and split companions must match the release commit.
/// The final boolean records whether the extra structural rules were needed.
#[cfg(feature = "daemon-compat-435")]
pub fn seed_official_435(
    module: &str,
    paths: &[&Path],
    budget: u32,
    config: CheckConfig,
    candidates: &[String],
    worker_git: &str,
) -> Result<(ModuleCheck, Option<Resident>, bool), OleanError> {
    let (report, base, extended) = load_and_check(
        module,
        paths,
        ExportMode::Slice,
        budget,
        config,
        Some(worker_git),
    )?;
    let resident = Resident::new(base, &report, candidates, config);
    Ok((report, resident, extended))
}
