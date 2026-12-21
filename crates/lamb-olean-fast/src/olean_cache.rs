//! Resident validated `.olean` slice cache for repeated server checks.
//!
//! Entries retain the immutable canonicalized `IrView` and exact metadata,
//! keyed by `(module, mode, search_paths)`. Every lookup re-validates all
//! loaded `.olean` files (and `.server`/`.private` siblings) by metadata stamp
//! fail-closed before reusing the cached `IrView` for checking.

use crate::{
    checked, digest, display_name, ir, load_and_check_with_jobs, par_loader, primary_name,
    validated_export_raw, Loaded, ModuleCheck,
};
use lamb_kernel_core::{CheckConfig, CheckOutcome};
use lamb_olean_adapter::{ir_codec, ExportMode, OleanError};
use std::collections::{BTreeSet, HashMap};
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::time::Instant;

#[derive(Clone, Debug, PartialEq, Eq)]
struct FileStamp {
    path: PathBuf,
    present: Option<(u64, u64, u64, i64, i64, i64, i64)>,
}

impl FileStamp {
    fn capture(path: &Path) -> Self {
        let present = fs::metadata(path).ok().and_then(|m| {
            if !m.is_file() {
                return None;
            }
            #[cfg(unix)]
            {
                Some((
                    m.dev(),
                    m.ino(),
                    m.len(),
                    m.mtime(),
                    m.mtime_nsec(),
                    m.ctime(),
                    m.ctime_nsec(),
                ))
            }
            #[cfg(not(unix))]
            {
                let _ = m;
                None
            }
        });
        Self {
            path: path.to_path_buf(),
            present,
        }
    }

    fn unchanged(&self) -> bool {
        Self::capture(&self.path) == *self
    }
}

#[derive(Clone, Hash, PartialEq, Eq)]
struct CacheKey {
    module: String,
    is_slice: bool,
    search_paths: Vec<PathBuf>,
}

struct CachedModule {
    view: ir::IrView<'static>,
    ir_sha256: String,
    lkir_bytes: usize,
    decls_exported: usize,
    modules_loaded: usize,
    lean_version: String,
    stamps: Vec<FileStamp>,
}

/// Thread-local/server-owned resident cache of validated `.olean` IR views.
#[derive(Default)]
pub struct OleanCache {
    entries: HashMap<CacheKey, CachedModule>,
    hits: u64,
    misses: u64,
}

impl OleanCache {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn hits(&self) -> u64 {
        self.hits
    }

    pub fn misses(&self) -> u64 {
        self.misses
    }

    /// Check `module`, reusing the cached validated `IrView` if every source
    /// `.olean` (and `.server`/`.private` sibling) stamp is unchanged.
    /// Returns `(ModuleCheck, cache_hit)`.
    pub fn check_module_parallel(
        &mut self,
        module: &str,
        paths: &[&Path],
        mode: ExportMode,
        budget: u32,
        config: CheckConfig,
        jobs: usize,
    ) -> Result<(ModuleCheck, bool), OleanError> {
        let key = CacheKey {
            module: module.to_owned(),
            is_slice: matches!(mode, ExportMode::Slice),
            search_paths: paths.iter().map(|p| p.to_path_buf()).collect(),
        };
        if let Some(entry) = self.entries.get(&key) {
            if entry.stamps.iter().all(FileStamp::unchanged) {
                self.hits += 1;
                let report = Self::run_check(entry, budget, config, jobs);
                return Ok((report, true));
            }
            self.entries.remove(&key);
        }
        self.misses += 1;
        let export_start = Instant::now();
        let Loaded {
            raw_pool,
            levels,
            exprs,
            decls,
            modules_loaded,
            lean_version,
            official_435: _,
            loaded_files,
        } = par_loader::export_module_parallel(module, paths, mode, jobs)?;
        let stamps: Vec<FileStamp> = loaded_files.iter().map(|p| FileStamp::capture(p)).collect();
        let view = validated_export_raw(&raw_pool, &levels, &exprs, &decls)?;
        drop((raw_pool, levels, exprs, decls));
        let (ir_sha256, lkir_bytes) = digest::canonical(&view).map_err(|e| {
            ir_codec::pack_to_bin(&view.doc)
                .err()
                .unwrap_or_else(|| OleanError::Format(e.to_string()))
        })?;
        let mmap_export_ns = export_start.elapsed().as_nanos();
        let decls_exported = view.decls.len();
        let entry = CachedModule {
            view,
            ir_sha256,
            lkir_bytes,
            decls_exported,
            modules_loaded,
            lean_version,
            stamps,
        };
        let mut report = Self::run_check(&entry, budget, config, jobs);
        report.mmap_export_ns = mmap_export_ns;
        self.entries.insert(key, entry);
        Ok((report, false))
    }

    fn run_check(
        entry: &CachedModule,
        budget: u32,
        config: CheckConfig,
        jobs: usize,
    ) -> ModuleCheck {
        let mut axioms = vec![0; entry.decls_exported.max(1)];
        let start = Instant::now();
        let outcome: CheckOutcome = lamb_kernel_fast::check_typed(
            &entry.view,
            budget,
            config,
            &mut axioms,
            jobs,
        )
        .unwrap_or_else(|| {
            checked(
                &entry.view,
                &mut vec![0; budget as usize],
                config,
                &mut axioms,
                false,
            )
        });
        let kernel_check_ns = start.elapsed().as_nanos();
        let first_error_decl = outcome
            .first_error_name_idx
            .filter(|&n| n != 0)
            .map(|n| display_name(&entry.view, n))
            .or_else(|| {
                outcome
                    .first_error_decl_idx
                    .and_then(|i| primary_name(&entry.view, i))
            });
        let used_axioms = axioms
            .into_iter()
            .take(outcome.used_axioms_count as usize)
            .filter(|&n| n != 0)
            .map(|n| display_name(&entry.view, n))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        ModuleCheck {
            ir_sha256: entry.ir_sha256.clone(),
            lkir_bytes: entry.lkir_bytes,
            decls_exported: entry.decls_exported,
            modules_loaded: entry.modules_loaded,
            lean_version: entry.lean_version.clone(),
            outcome,
            used_axioms,
            first_error_decl,
            mmap_export_ns: 0,
            kernel_check_ns,
        }
    }
}

#[allow(dead_code)]
fn _keep_import(_: fn(&str, &[&Path], ExportMode, u32, CheckConfig, Option<&str>, Option<usize>, bool) -> Result<(ModuleCheck, ir::IrView<'static>, bool), OleanError>) {
    let _ = load_and_check_with_jobs;
}
