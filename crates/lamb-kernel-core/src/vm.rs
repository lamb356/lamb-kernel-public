//! Iterative, zero-recursion, zero-alloc Kernel Virtual Machine (`KernelState`):
//! implements `infer_type`, `whnf`, `whnf_core`, `is_def_eq`, `ensure_sort`, `is_prop`,
//! lazy delta-height unfolding (`RedHints`), proof irrelevance, lambda/struct eta,
//! `Quot.lift`, `Rec` iota & K-like reduction, and `Nat`/`String` literal reduction.

use core::cmp::Ordering;

use crate::expr_ops;
use crate::ir::RedHints;
use crate::level;
use crate::primitives::{
    floor_pow2, hash_u32, next_pow2_capped, BigNatSlice, BumpArena, DefEqMemo, EnvTable, ExprView,
    FlatStack, HashConsExpr, HashConsLevel, InferMemo, InternPool, LocalCtx, MemoTable, WhnfMemo,
    CONST_AXIOM, CONST_CTOR, CONST_DEF, CONST_INDUCT, CONST_OPAQUE, CONST_QUOT, CONST_REC,
    CONST_THM, MEMO_MAX_EPOCH, QUOT_KIND_LIFT, QUOT_KIND_MK, SENTINEL,
};
use crate::{CheckConfig, ErrorKind, MAX_MEMO_POW2};

pub const MAX_WHNF_STEPS: u32 = 100_000;
const MAX_VM_DEPTH: u32 = 4096;

// Special sentinels for EvalNatLit results (never valid InternPool string offsets)
const NAT_NONE: u32 = SENTINEL;
const NAT_ZERO: u32 = SENTINEL - 1;

// VM frame tags
const F_INFER_APP: u32 = 1;
const F_INFER_LAM: u32 = 2;
const F_INFER_FORALL: u32 = 3;
const F_INFER_LET: u32 = 4;
const F_INFER_PROJ: u32 = 5;
const F_WHNF: u32 = 6;
const F_EVAL_NAT: u32 = 7;
const F_DEFEQ: u32 = 8;
const F_INFER_APP_SPINE: u32 = 9;
const F_INFER_LAM_TEL: u32 = 10;
const F_INFER_FORALL_TEL: u32 = 11;
const F_INFER_LET_TEL: u32 = 12;

// F_WHNF stages
const W_PROJ: u32 = 1;
const W_APP_HEAD: u32 = 2;
const W_QUOT_LIFT: u32 = 3;
const W_NAT_SUCC: u32 = 4;
const W_NAT_BIN_0: u32 = 5;
const W_NAT_BIN_1: u32 = 6;
const W_REC_MAJOR: u32 = 7;
const W_REC_K_INFER: u32 = 8;
const W_REC_K_WHNF: u32 = 9;
const W_REC_K_DEFEQ: u32 = 10;
const W_REC_SETA_INFER: u32 = 11;
const W_REC_SETA_WHNF: u32 = 12;

// F_DEFEQ stages (bits 0..5 of stage_and_flags)
const DE_WHNF_A: u32 = 1;
const DE_WHNF_B: u32 = 2;
const DE_PI_INFER_T: u32 = 3;
const DE_PI_INFER_TTY: u32 = 4;
const DE_PI_WHNF_TTY: u32 = 5;
const DE_PI_INFER_S: u32 = 6;
const DE_PI_CHECK_TY: u32 = 7;
const DE_BINDER_DOM: u32 = 8;
const DE_BINDER_BODY: u32 = 9;
const DE_DELTA_SAME_ARG: u32 = 10;
const DE_DELTA_T: u32 = 11;
const DE_DELTA_S: u32 = 12;
const DE_DELTA_BOTH_T: u32 = 13;
const DE_NAT_0: u32 = 14;
const DE_NAT_1: u32 = 15;
const DE_LAM_ETA_INFER: u32 = 16;
const DE_LAM_ETA_WHNF: u32 = 17;
const DE_LAM_ETA_DOM: u32 = 18;
const DE_LAM_ETA_BODY: u32 = 19;
const DE_PROJ_EQ: u32 = 20;
const DE_APP_HEAD: u32 = 21;
const DE_APP_ARG: u32 = 22;
const DE_SETA_INFER_C: u32 = 23;
const DE_SETA_INFER_O: u32 = 24;
const DE_SETA_TY_EQ: u32 = 25;
const DE_SETA_FIELD: u32 = 26;
const DE_TAIL_RETURN: u32 = 27;
const DE_TEL_DOM: u32 = 28;

const DE_STAGE_MASK: u32 = 0x3f;
const DE_FLAG_LCTX_PUSHED: u32 = 1 << 8;
const DE_FLAG_SETA_SIDE1: u32 = 1 << 9;

#[derive(Clone, Copy)]
enum VmTask {
    Infer(u32),
    Whnf { e: u32, unfold_delta: bool },
    DefEq { a: u32, b: u32 },
    EvalNatLit(u32),
}

#[derive(Clone, Copy)]
enum VmVal {
    Word(u32),
    NatLit(u32, u32), // (base_sidx_or_sentinel, succ_count)
    ErrCaught,
}

enum WhnfAppStep {
    Continue(u32),
    Done(DispatchOut),
}

#[inline]
const fn is_fatal_vm_error(e: ErrorKind) -> bool {
    matches!(
        e,
        ErrorKind::ArenaOom | ErrorKind::StackOverflow | ErrorKind::WhnfLimit
    )
}

#[inline]
const fn is_defeq_catch_stage(stage: u32) -> bool {
    matches!(
        stage,
        DE_PI_INFER_T
            | DE_PI_INFER_TTY
            | DE_PI_WHNF_TTY
            | DE_PI_INFER_S
            | DE_LAM_ETA_INFER
            | DE_SETA_INFER_C
            | DE_SETA_INFER_O
    )
}

pub struct KernelState<'a> {
    pub arena: BumpArena<'a>,
    pub stack: FlatStack,
    pub pool: InternPool,
    pub levels: HashConsLevel,
    pub exprs: HashConsExpr,
    pub env: EnvTable,
    pub lctx: LocalCtx,
    pub defeq_memo: DefEqMemo,
    pub whnf_memo: WhnfMemo,
    pub infer_memo: InferMemo,
    pub dag_scratch: expr_ops::DagScratch,
    pub requested_memo_pow2: u32,
    unfold_cache_off: u32,
    unfold_cache_mask: u32,
    cached_nat_const: u32,
    cached_str_const: u32,
    pub env_epoch: u32,
    base_epoch: u32,
    pub in_placeholder: bool,
    placeholder_nonce: u32,
    pub perm_floor: u32,
    pub nmap_off: u32,
    pub lmap_off: u32,
    pub emap_off: u32,
    pub emap_len: u32,
    pub quot_initialized: bool,
    pub any_unsafe_declared: bool,
    pub any_partial_declared: bool,
    pub next_fvar: u32,
    pub exprs_visited: u64,
    pub has_sorry_ax: bool,
    pub used_axioms_count: u32,
    // Well-known interned names
    pub nm_nat: u32,
    pub nm_nat_zero: u32,
    pub nm_nat_succ: u32,
    pub nm_nat_add: u32,
    pub nm_nat_sub: u32,
    pub nm_nat_mul: u32,
    pub nm_nat_pow: u32,
    pub nm_nat_div: u32,
    pub nm_nat_mod: u32,
    pub nm_nat_beq: u32,
    pub nm_nat_ble: u32,
    pub nm_bool_true: u32,
    pub nm_bool_false: u32,
    pub nm_string: u32,
    pub nm_string_mk: u32,
    pub nm_char: u32,
    pub nm_char_of_nat: u32,
    pub nm_list_nil: u32,
    pub nm_list_cons: u32,
    pub nm_eq: u32,
    pub nm_quot: u32,
    pub nm_quot_mk: u32,
    pub nm_quot_lift: u32,
    pub nm_quot_ind: u32,
}

impl<'a> KernelState<'a> {
    /// Initialize all 8 arena primitives inside `buf` with adaptive sizing for both tiny
    /// arenas and multi-million-word benchmarks.
    #[cold]
    #[inline(never)]
    pub fn new(
        buf: &'a mut [u32],
        config: CheckConfig,
        hint_n_names: u32,
        hint_n_levels: u32,
        hint_n_exprs: u32,
        hint_n_decls: u32,
    ) -> Result<Self, ErrorKind> {
        if config.memo_pow2 > MAX_MEMO_POW2 {
            return Err(ErrorKind::InvalidMemoPow2);
        }
        let mut arena = BumpArena::new(buf);
        let cap = arena.cap();

        // 1. Validate requested memo_pow2 fits, then auto-scale DefEq/Whnf/Infer memos
        //    gracefully when arena budget is ample (preserving outcome.memo_pow2 == config.memo_pow2).
        let (defeq_pow2, whnf_pow2, infer_pow2) = if config.memo_pow2 == 0 {
            (0, 0, 0)
        } else {
            let req_words =
                MemoTable::words_needed(config.memo_pow2).ok_or(ErrorKind::InvalidMemoPow2)?;
            if req_words > arena.free_words() {
                return Err(ErrorKind::ArenaOom);
            }
            if config.memo_pow2 < 12 {
                let rem_after_d = arena.free_words().saturating_sub(req_words);
                let mut wp = config.memo_pow2;
                while wp > 0 {
                    if let Some(w) = MemoTable::words_needed(wp) {
                        if w <= rem_after_d / 16 {
                            break;
                        }
                    }
                    wp -= 1;
                }
                let mut ip = config.memo_pow2;
                while ip > 0 {
                    if let Some(w) = MemoTable::words_needed(ip) {
                        if w <= rem_after_d / 10 {
                            break;
                        }
                    }
                    ip -= 1;
                }
                (config.memo_pow2, wp, ip)
            } else {
                let mut hlog = 0u32;
                let mut v = hint_n_exprs.max(1);
                while v > 1 && hlog < 20 {
                    v >>= 1;
                    hlog += 1;
                }
                // Scale DefEq/Whnf/Infer memo tables proportionally to module size (`hlog`)
                // and arena budget (`cap`) so small modules avoid multi-MB zeroing while
                // large modules get near-zero evictions.
                let dt = config.memo_pow2.max(hlog.clamp(14, 18));
                let max_d = cap / 12;
                let mut dp = dt;
                while dp > config.memo_pow2 {
                    if let Some(w) = MemoTable::words_needed(dp) {
                        if w <= max_d {
                            break;
                        }
                    }
                    dp -= 1;
                }
                let d_words = MemoTable::words_needed(dp).unwrap_or(req_words);
                let rem1 = arena.free_words().saturating_sub(d_words);

                let wt = hlog.clamp(13, 17);
                let max_w = rem1 / 14;
                let mut wp = wt;
                while wp > 0 {
                    if let Some(w) = MemoTable::words_needed(wp) {
                        if w <= max_w {
                            break;
                        }
                    }
                    wp -= 1;
                }
                let w_words = MemoTable::words_needed(wp).unwrap_or(0);
                let rem2 = rem1.saturating_sub(w_words);

                let it = hlog.saturating_add(1).clamp(14, 18);
                let max_i = if rem2 >= 2_000_000 {
                    rem2 / 5
                } else {
                    rem2 / 10
                };
                let mut ip = it;
                while ip > 0 {
                    if let Some(w) = MemoTable::words_needed(ip) {
                        if w <= max_i {
                            break;
                        }
                    }
                    ip -= 1;
                }
                (dp, wp, ip)
            }
        };
        let defeq_memo = DefEqMemo::new_in(&mut arena, defeq_pow2)?;
        let whnf_memo = WhnfMemo::new_in(&mut arena, whnf_pow2)?;
        let infer_memo = InferMemo::new_in(&mut arena, infer_pow2)?;
        let (unfold_cache_off, unfold_cache_mask) = if config.memo_pow2 > 0 {
            let free = arena.free_words();
            let slots = if free >= 65_536 {
                let cap_slots = if free >= 2_097_152 { 16_384u32 } else { 4_096u32 };
                next_pow2_capped(hint_n_decls.saturating_mul(2).max(512), 512, cap_slots)
            } else {
                0u32
            };
            if slots > 0 {
                let off = arena.alloc_perm_zeroed(slots * 3)?;
                (off, slots - 1)
            } else {
                (0, 0)
            }
        } else {
            (0, 0)
        };

        // 3. Adaptively size hash buckets, FlatStack, DagScratch, and LocalCtx from remaining space
        let rem = arena.free_words();
        let max_bucket_budget = floor_pow2(rem / 32).max(4);
        let str_buckets = next_pow2_capped(
            hint_n_names.saturating_mul(2).max(32),
            4,
            max_bucket_budget.min(1 << 16),
        );
        let name_buckets = next_pow2_capped(
            hint_n_names.saturating_mul(2).max(32),
            4,
            max_bucket_budget.min(1 << 16),
        );
        let lvl_buckets = next_pow2_capped(
            hint_n_levels.saturating_mul(2).max(16),
            4,
            max_bucket_budget.min(1 << 15),
        );
        let perm_expr_pow2 = next_pow2_capped(
            hint_n_exprs.saturating_mul(2).max(64),
            4,
            floor_pow2(rem / 16).max(4).min(1 << 19),
        );
        let ephem_expr_pow2 = next_pow2_capped(
            hint_n_exprs.saturating_mul(4).max(256),
            4,
            floor_pow2(rem / 10).max(4).min(1 << 20),
        );
        let env_buckets = next_pow2_capped(
            hint_n_decls.saturating_mul(4).max(32),
            4,
            max_bucket_budget.min(1 << 16),
        );

        let mut pool = InternPool::new_in(&mut arena, str_buckets, name_buckets)?;
        let levels = HashConsLevel::new_in(&mut arena, lvl_buckets)?;
        let exprs = HashConsExpr::new_in_tiered(&mut arena, perm_expr_pow2, ephem_expr_pow2)?;
        let env_slab_words = hint_n_decls
            .saturating_mul(16)
            .min(arena.free_words() / 32);
        let env = EnvTable::new_in_with_slab(&mut arena, env_buckets, env_slab_words)?;

        let rem2 = arena.free_words();
        let dag_cap = if rem2 >= 2_097_152 {
            8_192
        } else if rem2 >= 524_288 {
            2_048
        } else if rem2 >= 65_536 {
            512
        } else {
            0
        };
        let dag_scratch = expr_ops::DagScratch::new_in(&mut arena, dag_cap)?;

        let rem2b = arena.free_words();
        let stack_cap = if rem2b >= 1_048_576 {
            65_536
        } else if rem2b >= 65_536 {
            (rem2b / 16).min(65_536)
        } else {
            (rem2b / 4).max(64).min(rem2b)
        };
        let stack = FlatStack::new_in(&mut arena, stack_cap)?;

        let rem3 = arena.free_words();
        let lctx_max = (rem3 / 64).clamp(16, 4096);
        let lctx_buckets = next_pow2_capped(lctx_max, 4, 2048);
        let lctx = LocalCtx::new_in(&mut arena, lctx_max, lctx_buckets)?;

        // 4. Pre-intern well-known Lean 4 kernel names
        let nm_nat = pool.intern_path(&mut arena, &["Nat"])?;
        let nm_nat_zero = pool.intern_path(&mut arena, &["Nat", "zero"])?;
        let nm_nat_succ = pool.intern_path(&mut arena, &["Nat", "succ"])?;
        let nm_nat_add = pool.intern_path(&mut arena, &["Nat", "add"])?;
        let nm_nat_sub = pool.intern_path(&mut arena, &["Nat", "sub"])?;
        let nm_nat_mul = pool.intern_path(&mut arena, &["Nat", "mul"])?;
        let nm_nat_pow = pool.intern_path(&mut arena, &["Nat", "pow"])?;
        let nm_nat_div = pool.intern_path(&mut arena, &["Nat", "div"])?;
        let nm_nat_mod = pool.intern_path(&mut arena, &["Nat", "mod"])?;
        let nm_nat_beq = pool.intern_path(&mut arena, &["Nat", "beq"])?;
        let nm_nat_ble = pool.intern_path(&mut arena, &["Nat", "ble"])?;
        let nm_bool_true = pool.intern_path(&mut arena, &["Bool", "true"])?;
        let nm_bool_false = pool.intern_path(&mut arena, &["Bool", "false"])?;
        let nm_string = pool.intern_path(&mut arena, &["String"])?;
        let nm_string_mk = pool.intern_path(&mut arena, &["String", "mk"])?;
        let nm_char = pool.intern_path(&mut arena, &["Char"])?;
        let nm_char_of_nat = pool.intern_path(&mut arena, &["Char", "ofNat"])?;
        let nm_list_nil = pool.intern_path(&mut arena, &["List", "nil"])?;
        let nm_list_cons = pool.intern_path(&mut arena, &["List", "cons"])?;
        let nm_eq = pool.intern_path(&mut arena, &["Eq"])?;
        let nm_quot = pool.intern_path(&mut arena, &["Quot"])?;
        let nm_quot_mk = pool.intern_path(&mut arena, &["Quot", "mk"])?;
        let nm_quot_lift = pool.intern_path(&mut arena, &["Quot", "lift"])?;
        let nm_quot_ind = pool.intern_path(&mut arena, &["Quot", "ind"])?;

        Ok(Self {
            arena,
            stack,
            pool,
            levels,
            exprs,
            env,
            lctx,
            defeq_memo,
            whnf_memo,
            infer_memo,
            dag_scratch,
            requested_memo_pow2: config.memo_pow2,
            unfold_cache_off,
            unfold_cache_mask,
            cached_nat_const: SENTINEL,
            cached_str_const: SENTINEL,
            env_epoch: 0,
            base_epoch: 0,
            in_placeholder: false,
            placeholder_nonce: 1 << 20,
            perm_floor: 0,
            nmap_off: 0,
            lmap_off: 0,
            emap_off: 0,
            emap_len: 0,
            quot_initialized: false,
            any_unsafe_declared: false,
            any_partial_declared: false,
            next_fvar: 0x8000_0000,
            exprs_visited: 0,
            has_sorry_ax: false,
            used_axioms_count: 0,
            nm_nat,
            nm_nat_zero,
            nm_nat_succ,
            nm_nat_add,
            nm_nat_sub,
            nm_nat_mul,
            nm_nat_pow,
            nm_nat_div,
            nm_nat_mod,
            nm_nat_beq,
            nm_nat_ble,
            nm_bool_true,
            nm_bool_false,
            nm_string,
            nm_string_mk,
            nm_char,
            nm_char_of_nat,
            nm_list_nil,
            nm_list_cons,
            nm_eq,
            nm_quot,
            nm_quot_mk,
            nm_quot_lift,
            nm_quot_ind,
        })
    }

    /// Globally unique synthetic FVar (`>= 0x8000_0000`) for `add_induct` / `add_quot`
    /// elaboration where FVars can outlive `lctx` scopes. Never collides with VM `lctx_fvar`s.
    pub fn fresh_fvar(&mut self) -> Result<(u32, u32), ErrorKind> {
        let id = self.next_fvar;
        self.next_fvar = id.checked_add(1).ok_or(ErrorKind::StackOverflow)?;
        let fexpr = self.exprs.mk_fvar(&mut self.arena, id)?;
        Ok((id, fexpr))
    }

    /// Depth-indexed FVar id (`fid = lctx.len() < 0x8000_0000`) for strictly LIFO VM scopes.
    #[inline]
    fn lctx_fvar_id(&self) -> Result<u32, ErrorKind> {
        let id = self.lctx.len();
        if id >= 0x8000_0000 {
            return Err(ErrorKind::StackOverflow);
        }
        Ok(id)
    }

    /// Depth-indexed FVar (`fid = lctx.len() < 0x8000_0000`) for strictly LIFO VM binder scopes
    /// (`Lam`/`Forall`/`Let`/`DefEq`). Enables massive `HashConsExpr` + memo reuse across binders!
    #[inline]
    fn lctx_fvar(&mut self) -> Result<(u32, u32), ErrorKind> {
        let id = self.lctx_fvar_id()?;
        let fexpr = self.exprs.mk_fvar(&mut self.arena, id)?;
        Ok((id, fexpr))
    }

    /// Enter an isolated temporary placeholder epoch (`env_epoch = placeholder_nonce >= 2^20`)
    /// without invalidating monotonic `base_epoch` caches.
    pub fn enter_placeholder_epoch(&mut self) -> Result<(), ErrorKind> {
        if self.placeholder_nonce >= MEMO_MAX_EPOCH {
            self.defeq_memo.clear(&mut self.arena)?;
            self.whnf_memo.clear(&mut self.arena)?;
            self.infer_memo.clear(&mut self.arena)?;
            self.placeholder_nonce = 1 << 20;
        } else {
            self.placeholder_nonce += 1;
        }
        self.in_placeholder = true;
        self.env_epoch = self.placeholder_nonce;
        Ok(())
    }

    /// Exit placeholder phase and restore monotonic `base_epoch`!
    #[inline]
    pub fn exit_placeholder_epoch(&mut self) {
        self.in_placeholder = false;
        self.env_epoch = self.base_epoch;
    }

    /// Reclaim ephemeral permanent allocations ONLY when arena headroom actually gets tight
    /// (never firing when >75-80% of the arena is free!).
    #[inline]
    pub fn maybe_reclaim_ephemeral(&mut self, force_before_pin: bool) -> Result<(), ErrorKind> {
        if self.lctx.len() != 0 {
            return Ok(());
        }
        let floor = self.perm_floor.max(self.env.max_perm_end());
        let grown = self.arena.pos().saturating_sub(floor);
        if grown < 4_096 {
            return Ok(());
        }
        let free = self.arena.free_words();
        let cap = self.arena.cap();
        let should_reclaim = self.exprs.ephem_load_high()
            || if force_before_pin {
                (free < cap / 5 && grown >= 1_048_576)
                    || (free < cap / 8 && grown >= 262_144)
                    || (free < cap / 12 && grown >= 32_768)
            } else {
                (free < cap / 5 && grown >= 1_572_864)
                    || (free < cap / 8 && grown >= 262_144)
                    || (free < cap / 16 && grown >= 16_384)
            };
        if !should_reclaim {
            return Ok(());
        }
        self.reclaim_ephemeral_slow(floor)
    }

    #[cold]
    #[inline(never)]
    fn reclaim_ephemeral_slow(&mut self, floor: u32) -> Result<(), ErrorKind> {
        self.exprs.reclaim_above(&mut self.arena, floor)?;
        self.levels.reclaim_above(&mut self.arena, floor)?;
        self.pool.reclaim_above(&mut self.arena, floor)?;
        if self.cached_nat_const != SENTINEL && self.cached_nat_const >= floor {
            self.cached_nat_const = SENTINEL;
        }
        if self.cached_str_const != SENTINEL && self.cached_str_const >= floor {
            self.cached_str_const = SENTINEL;
        }
        // Scrub any lazy IR-expr map entries pointing into reclaimed region
        if self.emap_len > 0 {
            let base = self.emap_off;
            let n = self.emap_len;
            let s = self.arena.slice_mut(base, n)?;
            for slot in s.iter_mut() {
                if *slot != SENTINEL && *slot >= floor {
                    *slot = SENTINEL;
                }
            }
        }
        // O(1) epoch bump invalidates all 3 memo tables + unfold_cache with ZERO memset!
        if self.base_epoch + 1 >= (1 << 20) {
            self.defeq_memo.clear(&mut self.arena)?;
            self.whnf_memo.clear(&mut self.arena)?;
            self.infer_memo.clear(&mut self.arena)?;
            if self.unfold_cache_mask > 0 {
                self.arena
                    .fill_words(self.unfold_cache_off, (self.unfold_cache_mask + 1) * 3, 0)?;
            }
            self.base_epoch = 0;
        } else {
            self.base_epoch += 1;
        }
        if !self.in_placeholder {
            self.env_epoch = self.base_epoch;
        }
        self.arena.truncate_perm(floor);
        Ok(())
    }

    #[inline]
    fn lookup_infer_cache(&mut self, e: u32) -> Result<Option<u32>, ErrorKind> {
        if !self.in_placeholder && self.exprs.is_closed(&self.arena, e)? {
            let c = self.exprs.get_cached_ty(&self.arena, e)?;
            if c != SENTINEL {
                self.infer_memo.hits += 1;
                return Ok(Some(c));
            }
            // Fall through to infer_memo if `e < floor` had an ephemeral `ty` that couldn't be
            // embedded directly in `e`.
            let floor = self.perm_floor.max(self.env.max_perm_end());
            if e >= floor {
                return Ok(None);
            }
        }
        let lctx_h = self.expr_lctx_hash(e)?;
        self.infer_memo
            .lookup_expr(&mut self.arena, e, false, lctx_h, self.env_epoch)
    }

    #[inline]
    fn store_infer_cache(&mut self, e: u32, ty: u32) -> Result<(), ErrorKind> {
        if !self.in_placeholder && self.exprs.is_closed(&self.arena, e)? {
            let floor = self.perm_floor.max(self.env.max_perm_end());
            if e >= floor || ty < floor {
                return self.exprs.set_cached_ty(&mut self.arena, e, ty);
            }
        }
        let lctx_h = self.expr_lctx_hash(e)?;
        self.infer_memo
            .insert_expr(&mut self.arena, e, false, lctx_h, self.env_epoch, ty)
    }

    #[inline]
    fn lookup_whnf_cache(
        &mut self,
        e: u32,
        unfold_delta: bool,
    ) -> Result<Option<u32>, ErrorKind> {
        let lctx_h = self.expr_lctx_hash(e)?;
        self.whnf_memo
            .lookup_expr(&mut self.arena, e, unfold_delta, lctx_h, self.env_epoch)
    }

    #[inline]
    fn store_whnf_cache(
        &mut self,
        e: u32,
        unfold_delta: bool,
        res: u32,
    ) -> Result<(), ErrorKind> {
        let lctx_h = self.expr_lctx_hash(e)?;
        self.whnf_memo
            .insert_expr(&mut self.arena, e, unfold_delta, lctx_h, self.env_epoch, res)
    }

    /// O(1) sound check: returns `true` only when `e` is guaranteed already in WHNF
    /// (for the given `unfold_delta` mode) without allocating a spine or touching caches.
    fn is_whnf_irreducible(&self, e: u32, unfold_delta: bool) -> Result<bool, ErrorKind> {
        match self.exprs.view(&self.arena, e)? {
            ExprView::BVar(_)
            | ExprView::Sort(_)
            | ExprView::Lam { .. }
            | ExprView::Forall { .. }
            | ExprView::LitNat(_)
            | ExprView::LitStr(_) => Ok(true),
            ExprView::FVar(fid) => match self.lctx.get(&self.arena, fid)? {
                Some((_, val)) => Ok(val == SENTINEL),
                None => Ok(true),
            },
            ExprView::Const { name, .. } => {
                if !unfold_delta {
                    return Ok(true);
                }
                if let Some(entry_off) = self.env.lookup(&self.arena, name)? {
                    let hdr = self.env.read_header(&self.arena, entry_off)?;
                    Ok(hdr.kind != CONST_DEF || hdr.hints == RedHints::Opaque)
                } else {
                    Ok(true)
                }
            }
            ExprView::App { .. } => {
                let head = expr_ops::get_app_head(&self.arena, &self.exprs, e)?;
                match self.exprs.view(&self.arena, head)? {
                    ExprView::FVar(fid) => match self.lctx.get(&self.arena, fid)? {
                        Some((_, val)) => Ok(val == SENTINEL),
                        None => Ok(true),
                    },
                    ExprView::Const { name, .. } => {
                        let Some(entry_off) = self.env.lookup(&self.arena, name)? else {
                            return Ok(true);
                        };
                        let hdr = self.env.read_header(&self.arena, entry_off)?;
                        match hdr.kind {
                            CONST_INDUCT | CONST_THM | CONST_OPAQUE => Ok(true),
                            CONST_CTOR => Ok(name != self.nm_nat_succ),
                            CONST_AXIOM => Ok(!self.is_nat_bin_op(name)),
                            CONST_QUOT => Ok(name != self.nm_quot_lift),
                            CONST_DEF => {
                                Ok((!unfold_delta || hdr.hints == RedHints::Opaque)
                                    && !self.is_nat_bin_op(name))
                            }
                            _ => Ok(false),
                        }
                    }
                    ExprView::Sort(_)
                    | ExprView::Forall { .. }
                    | ExprView::LitNat(_)
                    | ExprView::LitStr(_)
                    | ExprView::BVar(_) => Ok(true),
                    _ => Ok(false),
                }
            }
            _ => Ok(false),
        }
    }

    // -----------------------------------------------------------------------
    // Public iterative entry points
    // -----------------------------------------------------------------------

    pub fn infer_type(&mut self, e: u32) -> Result<u32, ErrorKind> {
        match self.run_vm(VmTask::Infer(e))? {
            VmVal::Word(w) => Ok(w),
            _ => Err(ErrorKind::Other),
        }
    }

    pub fn whnf(&mut self, e: u32) -> Result<u32, ErrorKind> {
        match self.run_vm(VmTask::Whnf {
            e,
            unfold_delta: true,
        })? {
            VmVal::Word(w) => Ok(w),
            _ => Err(ErrorKind::Other),
        }
    }

    #[allow(dead_code)]
    pub fn whnf_core(&mut self, e: u32) -> Result<u32, ErrorKind> {
        match self.run_vm(VmTask::Whnf {
            e,
            unfold_delta: false,
        })? {
            VmVal::Word(w) => Ok(w),
            _ => Err(ErrorKind::Other),
        }
    }

    pub fn is_def_eq(&mut self, a: u32, b: u32) -> Result<bool, ErrorKind> {
        match self.run_vm(VmTask::DefEq { a, b })? {
            VmVal::Word(w) => Ok(w != 0),
            _ => Err(ErrorKind::Other),
        }
    }

    pub fn ensure_sort(&mut self, e: u32) -> Result<u32, ErrorKind> {
        let ty = self.infer_type(e)?;
        let w = self.whnf(ty)?;
        match self.exprs.view(&self.arena, w)? {
            ExprView::Sort(l) => {
                level::normalize(&mut self.arena, &mut self.levels, &mut self.stack, l)
            }
            _ => Err(ErrorKind::TypeExpected),
        }
    }

    pub fn is_prop(&mut self, ty: u32) -> Result<bool, ErrorKind> {
        let s_ty = self.infer_type(ty)?;
        let w = self.whnf(s_ty)?;
        match self.exprs.view(&self.arena, w)? {
            ExprView::Sort(l) => {
                let nl = level::normalize(&mut self.arena, &mut self.levels, &mut self.stack, l)?;
                self.levels.is_zero(&self.arena, nl)
            }
            _ => Ok(false),
        }
    }

    // -----------------------------------------------------------------------
    // Helpers used inside the VM
    // -----------------------------------------------------------------------

    #[inline]
    fn expr_lctx_hash(&self, e: u32) -> Result<u64, ErrorKind> {
        let r = self.exprs.fvar_range(&self.arena, e)?;
        self.lctx.hash_at_len(&self.arena, r)
    }

    /// Wrap a `Lam` telescope's inferred body type `w` into a `Forall` telescope.
    #[allow(clippy::too_many_arguments)]
    fn finish_lam_tel(
        &mut self,
        e: u32,
        orig_tys_off: u32,
        fids_off: u32,
        count: u32,
        saved_lctx: u32,
        saved_scratch: u32,
        w: u32,
    ) -> Result<DispatchOut, ErrorKind> {
        self.lctx.pop_to(&mut self.arena, saved_lctx)?;
        let mut res = expr_ops::abstract_fvars_arena(
            &mut self.arena,
            &mut self.exprs,
            &mut self.stack,
            &mut self.dag_scratch,
            w,
            fids_off,
            count,
        )?;
        let mut k = count;
        while k > 0 {
            k -= 1;
            let bty = self.arena.get(orig_tys_off + k)?;
            res = self.exprs.mk_forall(&mut self.arena, 0, 0, bty, res)?;
        }
        self.arena.reset(saved_scratch);
        self.store_infer_cache(e, res)?;
        Ok(DispatchOut::Return(VmVal::Word(res)))
    }

    #[inline]
    fn pair_lctx_hash(&self, a: u32, b: u32) -> Result<u64, ErrorKind> {
        let ra = self.exprs.fvar_range(&self.arena, a)?;
        let rb = self.exprs.fvar_range(&self.arena, b)?;
        let r = if ra >= rb { ra } else { rb };
        self.lctx.hash_at_len(&self.arena, r)
    }

    #[inline]
    fn is_nat_bin_op(&self, name: u32) -> bool {
        name == self.nm_nat_add
            || name == self.nm_nat_sub
            || name == self.nm_nat_mul
            || name == self.nm_nat_pow
            || name == self.nm_nat_div
            || name == self.nm_nat_mod
            || name == self.nm_nat_beq
            || name == self.nm_nat_ble
    }

    fn is_nat_lit_or_ctor(&self, e: u32) -> Result<bool, ErrorKind> {
        match self.exprs.view(&self.arena, e)? {
            ExprView::LitNat(_) => Ok(true),
            ExprView::Const { name, .. } => Ok(name == self.nm_nat_zero),
            ExprView::App { fn_id, .. } => {
                if let ExprView::Const { name, .. } = self.exprs.view(&self.arena, fn_id)? {
                    Ok(name == self.nm_nat_succ)
                } else {
                    Ok(false)
                }
            }
            _ => Ok(false),
        }
    }

    fn unfold_const_expr(&mut self, const_e: u32) -> Result<Option<u32>, ErrorKind> {
        let use_cache = !self.in_placeholder && self.unfold_cache_mask > 0;
        let epoch_tag = self.env_epoch | 0x8000_0000;
        if use_cache {
            let slot = hash_u32(const_e) & self.unfold_cache_mask;
            let base = self.unfold_cache_off + slot * 3;
            let s = self.arena.read_arr::<3>(base)?;
            if s[0] == const_e && s[1] == epoch_tag {
                return Ok(if s[2] == SENTINEL { None } else { Some(s[2]) });
            }
        }
        let ExprView::Const {
            name,
            ls_off,
            ls_len,
        } = self.exprs.view(&self.arena, const_e)?
        else {
            return Ok(None);
        };
        let res = self.unfold_const(name, ls_off, ls_len)?;
        if use_cache {
            let slot = hash_u32(const_e) & self.unfold_cache_mask;
            let base = self.unfold_cache_off + slot * 3;
            self.arena
                .write_arr(base, &[const_e, epoch_tag, res.unwrap_or(SENTINEL)])?;
        }
        Ok(res)
    }

    fn unfold_const(
        &mut self,
        name: u32,
        ls_off: u32,
        ls_len: u32,
    ) -> Result<Option<u32>, ErrorKind> {
        let Some(entry_off) = self.env.lookup(&self.arena, name)? else {
            return Ok(None);
        };
        let hdr = self.env.read_header(&self.arena, entry_off)?;
        if hdr.kind != CONST_DEF {
            return Ok(None);
        }
        let val = hdr.val_or_extra0;
        let inst = expr_ops::subst_expr_levels(
            &mut self.arena,
            &mut self.levels,
            &mut self.exprs,
            &mut self.stack,
            &mut self.dag_scratch,
            val,
            hdr.lparams_off,
            hdr.lparams_len,
            ls_off,
            ls_len,
        )?;
        Ok(Some(inst))
    }

    fn head_and_delta_priority(&self, e: u32) -> Result<(u32, Option<(u8, u32)>), ErrorKind> {
        let head = expr_ops::get_app_head(&self.arena, &self.exprs, e)?;
        let ExprView::Const { name, .. } = self.exprs.view(&self.arena, head)? else {
            return Ok((head, None));
        };
        let Some(entry_off) = self.env.lookup(&self.arena, name)? else {
            return Ok((head, None));
        };
        let hdr = self.env.read_header(&self.arena, entry_off)?;
        if hdr.kind != CONST_DEF {
            return Ok((head, None));
        }
        let prio = match hdr.hints {
            RedHints::Abbrev => (3, u32::MAX),
            RedHints::Regular(h) => (2, h),
            RedHints::Opaque => (1, 0),
        };
        Ok((head, Some(prio)))
    }

    fn unfold_head_once(&mut self, e: u32) -> Result<Option<u32>, ErrorKind> {
        if matches!(self.exprs.view(&self.arena, e)?, ExprView::Const { .. }) {
            return self.unfold_const_expr(e);
        }
        let mark = self.arena.mark();
        let res = (|| -> Result<Option<u32>, ErrorKind> {
            let (head, args_off, args_len) =
                expr_ops::collect_app_spine(&mut self.arena, &self.exprs, e)?;
            if matches!(self.exprs.view(&self.arena, head)?, ExprView::Const { .. }) {
                if let Some(unfolded) = self.unfold_const_expr(head)? {
                    let app = if args_len == 0 {
                        unfolded
                    } else if matches!(self.exprs.view(&self.arena, unfolded)?, ExprView::Lam { .. }) {
                        self.beta_reduce_spine(unfolded, args_off, args_len)?
                    } else {
                        self.exprs
                            .mk_apps_arena(&mut self.arena, unfolded, args_off, args_len)?
                    };
                    return Ok(Some(app));
                }
            }
            Ok(None)
        })();
        self.arena.reset(mark);
        res
    }

    fn same_const_head(&mut self, h1: u32, h2: u32) -> Result<bool, ErrorKind> {
        if h1 == h2 {
            return Ok(matches!(
                self.exprs.view(&self.arena, h1)?,
                ExprView::Const { .. }
            ));
        }
        match (
            self.exprs.view(&self.arena, h1)?,
            self.exprs.view(&self.arena, h2)?,
        ) {
            (
                ExprView::Const {
                    name: n1,
                    ls_off: o1,
                    ls_len: l1,
                },
                ExprView::Const {
                    name: n2,
                    ls_off: o2,
                    ls_len: l2,
                },
            ) => {
                if n1 != n2 || l1 != l2 {
                    return Ok(false);
                }
                let mut i = 0u32;
                while i < l1 {
                    let x = self.arena.get(o1 + i)?;
                    let y = self.arena.get(o2 + i)?;
                    if !level::level_eq(&mut self.arena, &mut self.levels, &mut self.stack, x, y)? {
                        return Ok(false);
                    }
                    i += 1;
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    #[cold]
    #[inline(never)]
    fn expand_lit_str(&mut self, sidx: u32) -> Result<Option<u32>, ErrorKind> {
        if !self.env.contains(&self.arena, self.nm_string_mk)?
            || !self.env.contains(&self.arena, self.nm_list_nil)?
            || !self.env.contains(&self.arena, self.nm_list_cons)?
            || !self.env.contains(&self.arena, self.nm_char_of_nat)?
        {
            return Ok(None);
        }
        let char_ty = self.exprs.mk_const(&mut self.arena, &self.levels, self.nm_char, &[])?;
        let z = self.levels.lvl_zero();
        let nil = self
            .exprs
            .mk_const(&mut self.arena, &self.levels, self.nm_list_nil, &[z])?;
        let mut list = self.exprs.mk_app(&mut self.arena, nil, char_ty)?;
        let cons = self
            .exprs
            .mk_const(&mut self.arena, &self.levels, self.nm_list_cons, &[z])?;
        let cons_char = self.exprs.mk_app(&mut self.arena, cons, char_ty)?;
        let of_nat =
            self.exprs
                .mk_const(&mut self.arena, &self.levels, self.nm_char_of_nat, &[])?;

        let mut end_pos = self.pool.str_len(&self.arena, sidx)?;
        let mut cp_buf = [0u8; 12];
        while let Some((cp, next_end)) = self.pool.prev_utf8_char(&self.arena, sidx, end_pos)? {
            end_pos = next_end;
            let n_digits = format_u32_dec(cp, &mut cp_buf);
            let digits_sl = cp_buf.get(..n_digits).ok_or(ErrorKind::Other)?;
            let lit_sid = self.pool.intern_bytes(&mut self.arena, digits_sl)?;
            let lit = self.exprs.mk_lit_nat_sid(&mut self.arena, lit_sid)?;
            let c_expr = self.exprs.mk_app(&mut self.arena, of_nat, lit)?;
            let step = self.exprs.mk_app(&mut self.arena, cons_char, c_expr)?;
            list = self.exprs.mk_app(&mut self.arena, step, list)?;
        }
        let smk = self
            .exprs
            .mk_const(&mut self.arena, &self.levels, self.nm_string_mk, &[])?;
        Ok(Some(self.exprs.mk_app(&mut self.arena, smk, list)?))
    }

    fn build_bignat_from_eval(
        &mut self,
        base_sidx: u32,
        succ_count: u32,
    ) -> Result<Option<BigNatSlice>, ErrorKind> {
        if base_sidx == NAT_NONE {
            return Ok(None);
        }
        if base_sidx == NAT_ZERO {
            return Ok(Some(BigNatSlice::from_u64(
                &mut self.arena,
                succ_count as u64,
            )?));
        }
        let Some(base) = BigNatSlice::from_interned_str(&mut self.arena, &self.pool, base_sidx)?
        else {
            return Ok(None);
        };
        if succ_count == 0 {
            Ok(Some(base))
        } else {
            Ok(Some(BigNatSlice::add_u32(
                &mut self.arena,
                base,
                succ_count,
            )?))
        }
    }

    #[cold]
    #[inline(never)]
    fn eval_nat_bin_op(
        &mut self,
        op_name: u32,
        b0: u32,
        s0: u32,
        b1: u32,
        s1: u32,
    ) -> Result<Option<u32>, ErrorKind> {
        let mark = self.arena.mark();
        let res = (|| -> Result<Option<u32>, ErrorKind> {
            let Some(x) = self.build_bignat_from_eval(b0, s0)? else {
                return Ok(None);
            };
            let Some(y) = self.build_bignat_from_eval(b1, s1)? else {
                return Ok(None);
            };
            if op_name == self.nm_nat_beq {
                let ord = BigNatSlice::cmp(&self.arena, x, y)?;
                let bn = if ord == Ordering::Equal {
                    self.nm_bool_true
                } else {
                    self.nm_bool_false
                };
                return Ok(Some(
                    self.exprs
                        .mk_const(&mut self.arena, &self.levels, bn, &[])?,
                ));
            }
            if op_name == self.nm_nat_ble {
                let ord = BigNatSlice::cmp(&self.arena, x, y)?;
                let bn = if ord != Ordering::Greater {
                    self.nm_bool_true
                } else {
                    self.nm_bool_false
                };
                return Ok(Some(
                    self.exprs
                        .mk_const(&mut self.arena, &self.levels, bn, &[])?,
                ));
            }
            let val_opt = if op_name == self.nm_nat_add {
                Some(BigNatSlice::add(&mut self.arena, x, y)?)
            } else if op_name == self.nm_nat_sub {
                Some(BigNatSlice::sub(&mut self.arena, x, y)?)
            } else if op_name == self.nm_nat_mul {
                Some(BigNatSlice::mul(&mut self.arena, x, y)?)
            } else if op_name == self.nm_nat_pow {
                BigNatSlice::pow_checked(&mut self.arena, x, y)?
            } else if op_name == self.nm_nat_div {
                Some(BigNatSlice::div_rem(&mut self.arena, x, y)?.0)
            } else if op_name == self.nm_nat_mod {
                Some(BigNatSlice::div_rem(&mut self.arena, x, y)?.1)
            } else {
                None
            };
            if let Some(v) = val_opt {
                let sid = BigNatSlice::to_interned_str(&mut self.arena, &mut self.pool, v)?;
                return Ok(Some(self.exprs.mk_lit_nat_sid(&mut self.arena, sid)?));
            }
            Ok(None)
        })();
        self.arena.reset(mark);
        res
    }

    /// Sound O(1) check: returns `true` only when `ty` (or any well-typed application
    /// of a value of type `ty`) is guaranteed NOT to live in `Prop` (i.e. `ty` peels `Forall`s
    /// to either `Sort _` or a `CONST_INDUCT` whose `sort_level` is provably non-zero).
    fn is_guaranteed_non_prop_type(&self, mut ty: u32) -> Result<bool, ErrorKind> {
        let mut steps = 0u32;
        while steps < 64 {
            match self.exprs.view(&self.arena, ty)? {
                ExprView::Sort(_) => return Ok(true),
                ExprView::Forall { body, .. } => {
                    ty = body;
                    steps += 1;
                }
                _ => {
                    if !self.in_placeholder && self.exprs.is_closed(&self.arena, ty)? {
                        let cty2 = self.exprs.get_cached_ty(&self.arena, ty)?;
                        if cty2 != SENTINEL {
                            if let ExprView::Sort(l) = self.exprs.view(&self.arena, cty2)? {
                                if self.levels.is_not_zero(&self.arena, l)? {
                                    return Ok(true);
                                }
                            }
                        }
                    }
                    let head = expr_ops::get_app_head(&self.arena, &self.exprs, ty)?;
                    if let ExprView::Const { name, .. } = self.exprs.view(&self.arena, head)? {
                        if let Some(entry_off) = self.env.lookup(&self.arena, name)? {
                            if self.env.read_header(&self.arena, entry_off)?.kind == CONST_INDUCT {
                                let ind = self.env.read_induct(&self.arena, entry_off)?;
                                if self.levels.is_not_zero(&self.arena, ind.sort_level)? {
                                    return Ok(true);
                                }
                            }
                        }
                    }
                    return Ok(false);
                }
            }
        }
        Ok(false)
    }

    fn can_skip_proof_irrel(&self, e: u32) -> Result<bool, ErrorKind> {
        match self.exprs.view(&self.arena, e)? {
            ExprView::Sort(_)
            | ExprView::Forall { .. }
            | ExprView::LitNat(_)
            | ExprView::LitStr(_) => Ok(true),
            ExprView::FVar(fid) => {
                if let Some((fty, _)) = self.lctx.get(&self.arena, fid)? {
                    return self.is_guaranteed_non_prop_type(fty);
                }
                Ok(false)
            }
            _ => {
                // O(1) node-cached non-Prop type check!
                if !self.in_placeholder && self.exprs.is_closed(&self.arena, e)? {
                    let cty = self.exprs.get_cached_ty(&self.arena, e)?;
                    if cty != SENTINEL && self.is_guaranteed_non_prop_type(cty)? {
                        return Ok(true);
                    }
                }
                let head = expr_ops::get_app_head(&self.arena, &self.exprs, e)?;
                if let ExprView::Const { name, .. } = self.exprs.view(&self.arena, head)? {
                    if let Some(entry_off) = self.env.lookup(&self.arena, name)? {
                        let hdr = self.env.read_header(&self.arena, entry_off)?;
                        if hdr.kind == CONST_INDUCT {
                            return Ok(true);
                        }
                        if hdr.kind == CONST_CTOR {
                            let c = self.env.read_ctor(&self.arena, entry_off)?;
                            if let Some(ind_off) = self.env.lookup(&self.arena, c.ind_name)? {
                                let ind = self.env.read_induct(&self.arena, ind_off)?;
                                if self.levels.is_not_zero(&self.arena, ind.sort_level)? {
                                    return Ok(true);
                                }
                            }
                        } else if hdr.kind != CONST_THM
                            && self.is_guaranteed_non_prop_type(hdr.ty)?
                        {
                            return Ok(true);
                        }
                    }
                }
                Ok(false)
            }
        }
    }

    /// Sound O(1) fast-path for `is_def_eq` BEFORE `DefEqMemo` lookup.
    fn defeq_fast_path(&mut self, a: u32, b: u32) -> Result<Option<bool>, ErrorKind> {
        if a == b {
            return Ok(Some(true));
        }
        let va = self.exprs.view(&self.arena, a)?;
        let vb = self.exprs.view(&self.arena, b)?;
        match (va, vb) {
            (ExprView::Sort(l1), ExprView::Sort(l2)) => {
                if l1 == l2 {
                    Ok(Some(true))
                } else {
                    Ok(Some(level::level_eq(
                        &mut self.arena,
                        &mut self.levels,
                        &mut self.stack,
                        l1,
                        l2,
                    )?))
                }
            }
            (ExprView::LitNat(i1), ExprView::LitNat(i2)) => Ok(Some(i1 == i2)),
            (ExprView::LitStr(i1), ExprView::LitStr(i2)) => Ok(Some(i1 == i2)),
            (
                ExprView::Const {
                    name: n1,
                    ls_off: o1,
                    ls_len: l1,
                },
                ExprView::Const {
                    name: n2,
                    ls_off: o2,
                    ls_len: l2,
                },
            ) if n1 == n2 && l1 == l2 => {
                if self.level_slices_eq(o1, l1, o2, l2)? {
                    Ok(Some(true))
                } else {
                    Ok(None)
                }
            }
            (
                ExprView::Sort(_)
                | ExprView::Forall { .. }
                | ExprView::Lam { .. }
                | ExprView::LitNat(_)
                | ExprView::LitStr(_),
                ExprView::Sort(_)
                | ExprView::Forall { .. }
                | ExprView::Lam { .. }
                | ExprView::LitNat(_)
                | ExprView::LitStr(_),
            ) => {
                // Only matching Forall/Forall or Lam/Lam could still be defeq
                let same_binder = matches!(
                    (va, vb),
                    (ExprView::Forall { .. }, ExprView::Forall { .. })
                        | (ExprView::Lam { .. }, ExprView::Lam { .. })
                );
                if same_binder {
                    Ok(None)
                } else {
                    Ok(Some(false))
                }
            }
            _ => Ok(None),
        }
    }

    fn try_nat_lit_succ_pair(&mut self, lit: u32, other: u32) -> Result<Option<(u32, u32)>, ErrorKind> {
        let ExprView::LitNat(sidx) = self.exprs.view(&self.arena, lit)? else {
            return Ok(None);
        };
        let ExprView::App { fn_id, arg_id } = self.exprs.view(&self.arena, other)? else {
            return Ok(None);
        };
        if !matches!(self.exprs.view(&self.arena, fn_id)?, ExprView::Const { name, .. } if name == self.nm_nat_succ)
        {
            return Ok(None);
        }
        let mark = self.arena.mark();
        let res = (|| -> Result<Option<(u32, u32)>, ErrorKind> {
            let Some(v) = BigNatSlice::from_interned_str(&mut self.arena, &self.pool, sidx)? else {
                return Ok(None);
            };
            let Some(prev) = BigNatSlice::pred(&mut self.arena, v)? else {
                return Ok(None);
            };
            let prev_sid = BigNatSlice::to_interned_str(&mut self.arena, &mut self.pool, prev)?;
            let prev_lit = self.exprs.mk_lit_nat_sid(&mut self.arena, prev_sid)?;
            Ok(Some((prev_lit, arg_id)))
        })();
        self.arena.reset(mark);
        res
    }

    // -----------------------------------------------------------------------
    // The Unified Zero-Recursion Kernel VM Loop
    // -----------------------------------------------------------------------

    fn run_vm(&mut self, init_task: VmTask) -> Result<VmVal, ErrorKind> {
        let base_sp = self.stack.len();
        let mut vm_depth: u32 = 0;
        let mut next_task: Option<VmTask> = Some(init_task);
        let mut deliver_val: Option<VmVal> = None;

        loop {
            // Phase 1: Dispatch a new VM task (or fail into Phase 3 unwind)
            if let Some(task) = next_task.take() {
                match self.dispatch_task(task, &mut vm_depth) {
                    Ok(DispatchOut::PushAndRun(child)) => {
                        next_task = Some(child);
                        continue;
                    }
                    Ok(DispatchOut::Return(val)) => {
                        deliver_val = Some(val);
                    }
                    Err(err) => {
                        match self.unwind_vm(base_sp, &mut vm_depth, err)? {
                            Some(()) => {
                                deliver_val = Some(VmVal::ErrCaught);
                            }
                            None => return Err(err),
                        }
                    }
                }
            }

            // Phase 2: Deliver `val` to the caller frame on top of `FlatStack`
            if let Some(val) = deliver_val.take() {
                if self.stack.len() == base_sp {
                    return Ok(val);
                }
                match self.resume_top_frame(val, &mut vm_depth) {
                    Ok(DispatchOut::PushAndRun(child)) => {
                        next_task = Some(child);
                    }
                    Ok(DispatchOut::Return(parent_val)) => {
                        deliver_val = Some(parent_val);
                    }
                    Err(err) => {
                        match self.unwind_vm(base_sp, &mut vm_depth, err)? {
                            Some(()) => {
                                deliver_val = Some(VmVal::ErrCaught);
                            }
                            None => return Err(err),
                        }
                    }
                }
            }
        }
    }

    /// Unwind `FlatStack` on error. Returns `Ok(Some(()))` if a catchable frame intercepted a
    /// non-fatal kernel error (leaving that frame on top of stack to receive `VmVal::ErrCaught`),
    /// or `Ok(None)` if completely unwound back to `base_sp`.
    #[cold]
    #[inline(never)]
    fn unwind_vm(
        &mut self,
        base_sp: u32,
        vm_depth: &mut u32,
        err: ErrorKind,
    ) -> Result<Option<()>, ErrorKind> {
        let fatal = is_fatal_vm_error(err);
        while self.stack.len() > base_sp {
            let tag = self.stack.peek(&self.arena)?;
            if !fatal && tag == F_DEFEQ {
                // Check stage word (at offset 8 from top: tag is 0, extra4..extra0 are 1..5, saved_scratch is 6, delta_steps is 7, stage_and_flags is 8)
                let sf = self.stack.peek_at(&self.arena, 8)?;
                if is_defeq_catch_stage(sf & DE_STAGE_MASK) {
                    return Ok(Some(()));
                }
            }
            if !fatal && tag == F_WHNF {
                // In F_WHNF frame [e_orig, cur_e, delta_bit|(stage<<4), steps, saved_scratch, args_off, args_len, ex0, ex1, ex2, ex3, F_WHNF],
                // delta_and_stage is at offset 9 from top.
                let ds = self.stack.peek_at(&self.arena, 9)?;
                let st = ds >> 4;
                if st == W_REC_SETA_INFER || st == W_REC_SETA_WHNF {
                    return Ok(Some(()));
                }
            }
            let _ = self.stack.pop(&self.arena)?;
            *vm_depth = vm_depth.saturating_sub(1);
            match tag {
                F_INFER_APP => {
                    let _ = self.stack.pop_arr::<5>(&self.arena)?;
                }
                F_INFER_LAM => {
                    let f = self.stack.pop_arr::<7>(&self.arena)?;
                    let sl = f[6];
                    if (sl & 3) == 2 {
                        self.lctx.pop_to(&mut self.arena, sl >> 2)?;
                    }
                }
                F_INFER_FORALL => {
                    let f = self.stack.pop_arr::<6>(&self.arena)?;
                    let sl = f[5];
                    let st = sl & 3;
                    if st == 2 || st == 3 {
                        self.lctx.pop_to(&mut self.arena, sl >> 2)?;
                    }
                }
                F_INFER_LET => {
                    let f = self.stack.pop_arr::<6>(&self.arena)?;
                    let sl = f[5];
                    if (sl & 7) == 4 {
                        self.lctx.pop_to(&mut self.arena, sl >> 3)?;
                    }
                }
                F_INFER_PROJ => {
                    let f = self.stack.pop_arr::<11>(&self.arena)?;
                    self.arena.reset(f[10]);
                }
                F_WHNF => {
                    let f = self.stack.pop_arr::<11>(&self.arena)?;
                    self.arena.reset(f[4]);
                }
                F_EVAL_NAT => {
                    let _ = self.stack.pop_arr::<2>(&self.arena)?;
                }
                F_DEFEQ => {
                    let f = self.stack.pop_arr::<12>(&self.arena)?;
                    if (f[4] & DE_FLAG_LCTX_PUSHED) != 0 {
                        self.lctx.pop_to(&mut self.arena, f[11])?;
                    }
                    self.arena.reset(f[6]);
                }
                F_INFER_APP_SPINE => {
                    let f = self.stack.pop_arr::<9>(&self.arena)?;
                    self.arena.reset(f[8]);
                }
                F_INFER_LAM_TEL | F_INFER_FORALL_TEL => {
                    let f = self.stack.pop_arr::<9>(&self.arena)?;
                    self.lctx.pop_to(&mut self.arena, f[7] >> 2)?;
                    self.arena.reset(f[8]);
                }
                F_INFER_LET_TEL => {
                    let f = self.stack.pop_arr::<9>(&self.arena)?;
                    self.lctx.pop_to(&mut self.arena, f[7] >> 3)?;
                    self.arena.reset(f[8]);
                }
                _ => return Err(ErrorKind::StackOverflow),
            }
        }
        Ok(None)
    }

    fn dispatch_task(&mut self, task: VmTask, vm_depth: &mut u32) -> Result<DispatchOut, ErrorKind> {
        match task {
            VmTask::Infer(e) => self.dispatch_infer(e, vm_depth),
            VmTask::Whnf { e, unfold_delta } => self.dispatch_whnf(e, unfold_delta, vm_depth),
            VmTask::DefEq { a, b } => self.dispatch_defeq(a, b, vm_depth),
            VmTask::EvalNatLit(e) => {
                if *vm_depth >= MAX_VM_DEPTH {
                    return Err(ErrorKind::StackOverflow);
                }
                *vm_depth += 1;
                self.stack.push_arr(&mut self.arena, &[0, 0, F_EVAL_NAT])?;
                Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                    e,
                    unfold_delta: true,
                }))
            }
        }
    }

    /// Zero-frame fast inference for leaf nodes (`FVar`/`Sort`/`LitNat`/`LitStr`),
    /// node-embedded / `InferMemo` hits, and `Const`.
    fn try_infer_fast(&mut self, e: u32) -> Result<Option<u32>, ErrorKind> {
        let view = self.exprs.view(&self.arena, e)?;
        match view {
            ExprView::BVar(_) => return Err(ErrorKind::MalformedIr),
            ExprView::FVar(fid) => {
                self.exprs_visited += 1;
                let Some((ty, _)) = self.lctx.get(&self.arena, fid)? else {
                    return Err(ErrorKind::Other);
                };
                return Ok(Some(ty));
            }
            ExprView::Sort(l) => {
                self.exprs_visited += 1;
                let next_l =
                    level::mk_norm_succ(&mut self.arena, &mut self.levels, &mut self.stack, l)?;
                return Ok(Some(
                    self.exprs.mk_sort(&mut self.arena, &self.levels, next_l)?,
                ));
            }
            ExprView::LitNat(_) => {
                self.exprs_visited += 1;
                if !self.in_placeholder && self.cached_nat_const != SENTINEL {
                    return Ok(Some(self.cached_nat_const));
                }
                let Some(entry_off) = self.env.lookup(&self.arena, self.nm_nat)? else {
                    return Err(ErrorKind::UnknownConstant);
                };
                let hdr = self.env.read_header(&self.arena, entry_off)?;
                if hdr.lparams_len != 0 {
                    return Err(ErrorKind::LevelParamArity);
                }
                let c = self
                    .exprs
                    .mk_const(&mut self.arena, &self.levels, self.nm_nat, &[])?;
                if !self.in_placeholder {
                    self.cached_nat_const = c;
                }
                return Ok(Some(c));
            }
            ExprView::LitStr(_) => {
                self.exprs_visited += 1;
                if !self.in_placeholder && self.cached_str_const != SENTINEL {
                    return Ok(Some(self.cached_str_const));
                }
                let Some(entry_off) = self.env.lookup(&self.arena, self.nm_string)? else {
                    return Err(ErrorKind::UnknownConstant);
                };
                let hdr = self.env.read_header(&self.arena, entry_off)?;
                if hdr.lparams_len != 0 {
                    return Err(ErrorKind::LevelParamArity);
                }
                let c = self
                    .exprs
                    .mk_const(&mut self.arena, &self.levels, self.nm_string, &[])?;
                if !self.in_placeholder {
                    self.cached_str_const = c;
                }
                return Ok(Some(c));
            }
            _ => {}
        }

        if let Some(hit) = self.lookup_infer_cache(e)? {
            self.exprs_visited += 1;
            return Ok(Some(hit));
        }

        if let ExprView::Const {
            name,
            ls_off,
            ls_len,
        } = view
        {
            self.exprs_visited += 1;
            let Some(entry_off) = self.env.lookup(&self.arena, name)? else {
                return Err(ErrorKind::UnknownConstant);
            };
            let hdr = self.env.read_header(&self.arena, entry_off)?;
            if ls_len != hdr.lparams_len {
                return Err(ErrorKind::LevelParamArity);
            }
            let ty = expr_ops::subst_expr_levels(
                &mut self.arena,
                &mut self.levels,
                &mut self.exprs,
                &mut self.stack,
                &mut self.dag_scratch,
                hdr.ty,
                hdr.lparams_off,
                hdr.lparams_len,
                ls_off,
                ls_len,
            )?;
            self.store_infer_cache(e, ty)?;
            return Ok(Some(ty));
        }
        Ok(None)
    }

    fn dispatch_infer(&mut self, e: u32, vm_depth: &mut u32) -> Result<DispatchOut, ErrorKind> {
        if let Some(ty) = self.try_infer_fast(e)? {
            return Ok(DispatchOut::Return(VmVal::Word(ty)));
        }
        self.exprs_visited += 1;

        match self.exprs.view(&self.arena, e)? {
            ExprView::App { fn_id, arg_id } => {
                if *vm_depth >= MAX_VM_DEPTH {
                    return Err(ErrorKind::StackOverflow);
                }
                // Telescope App spine optimization when arity >= 2
                if matches!(self.exprs.view(&self.arena, fn_id)?, ExprView::App { .. }) {
                    let saved_scratch = self.arena.mark();
                    let (head, args_off, args_len) =
                        expr_ops::collect_app_spine(&mut self.arena, &self.exprs, e)?;
                    if let Some(head_ty) = self.try_infer_fast(head)? {
                        return self.infer_app_spine_step(
                            e,
                            args_off,
                            args_len,
                            head_ty,
                            0,
                            0,
                            saved_scratch,
                            vm_depth,
                        );
                    }
                    *vm_depth += 1;
                    self.stack.push_arr(
                        &mut self.arena,
                        &[
                            e,
                            args_off,
                            args_len,
                            0,
                            0,
                            0,
                            0,
                            0,
                            saved_scratch,
                            F_INFER_APP_SPINE,
                        ],
                    )?;
                    return Ok(DispatchOut::PushAndRun(VmTask::Infer(head)));
                }
                if let Some(fn_ty) = self.try_infer_fast(fn_id)? {
                    if let ExprView::Forall { ty: dom, body, .. } =
                        self.exprs.view(&self.arena, fn_ty)?
                    {
                        if let Some(arg_ty) = self.try_infer_fast(arg_id)? {
                            if arg_ty == dom {
                                let res = expr_ops::instantiate1(
                                    &mut self.arena,
                                    &mut self.exprs,
                                    &mut self.stack,
                                    &mut self.dag_scratch,
                                    body,
                                    arg_id,
                                )?;
                                self.store_infer_cache(e, res)?;
                                return Ok(DispatchOut::Return(VmVal::Word(res)));
                            }
                            *vm_depth += 1;
                            self.stack.push_arr(
                                &mut self.arena,
                                &[e, arg_id, dom, body, 3, F_INFER_APP],
                            )?;
                            return Ok(DispatchOut::PushAndRun(VmTask::DefEq {
                                a: arg_ty,
                                b: dom,
                            }));
                        }
                        *vm_depth += 1;
                        self.stack.push_arr(
                            &mut self.arena,
                            &[e, arg_id, dom, body, 2, F_INFER_APP],
                        )?;
                        return Ok(DispatchOut::PushAndRun(VmTask::Infer(arg_id)));
                    }
                    *vm_depth += 1;
                    self.stack
                        .push_arr(&mut self.arena, &[e, arg_id, 0, 0, 1, F_INFER_APP])?;
                    return Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                        e: fn_ty,
                        unfold_delta: true,
                    }));
                }
                *vm_depth += 1;
                self.stack
                    .push_arr(&mut self.arena, &[e, arg_id, 0, 0, 0, F_INFER_APP])?;
                Ok(DispatchOut::PushAndRun(VmTask::Infer(fn_id)))
            }
            ExprView::Lam { name, bi, ty, body } => {
                if *vm_depth >= MAX_VM_DEPTH {
                    return Err(ErrorKind::StackOverflow);
                }
                if matches!(self.exprs.view(&self.arena, body)?, ExprView::Lam { .. }) {
                    let mut count = 1u32;
                    let mut cur = body;
                    while let ExprView::Lam { body: nb, .. } = self.exprs.view(&self.arena, cur)? {
                        count = count.checked_add(1).ok_or(ErrorKind::StackOverflow)?;
                        cur = nb;
                    }
                    let inner_body = cur;
                    let saved_scratch = self.arena.mark();
                    let saved_lctx = self.lctx.len();
                    let orig_tys_off = self.arena.alloc_scratch(count)?;
                    let fids_off = self.arena.alloc_scratch(count)?;
                    let fexprs_off = self.arena.alloc_scratch(count)?;
                    let mut c = e;
                    let mut bi_idx = 0u32;
                    while bi_idx < count {
                        let ExprView::Lam {
                            ty: lty, body: lb, ..
                        } = self.exprs.view(&self.arena, c)?
                        else {
                            break;
                        };
                        self.arena.set(orig_tys_off + bi_idx, lty)?;
                        c = lb;
                        bi_idx += 1;
                    }
                    return self.infer_lam_tel_advance(
                        e,
                        orig_tys_off,
                        count,
                        0,
                        inner_body,
                        fids_off,
                        fexprs_off,
                        saved_lctx,
                        saved_scratch,
                        vm_depth,
                    );
                }
                if let Some(ty_ty) = self.try_infer_fast(ty)? {
                    if matches!(self.exprs.view(&self.arena, ty_ty)?, ExprView::Sort(_)) {
                        let saved_lctx = self.lctx.len();
                        let (nfid, fexpr) = self.lctx_fvar()?;
                        self.lctx.push(&mut self.arena, nfid, ty, SENTINEL)?;
                        let body_inst = match expr_ops::instantiate1(
                            &mut self.arena,
                            &mut self.exprs,
                            &mut self.stack,
                            &mut self.dag_scratch,
                            body,
                            fexpr,
                        ) {
                            Ok(v) => v,
                            Err(err) => {
                                let _ = self.lctx.pop_to(&mut self.arena, saved_lctx);
                                return Err(err);
                            }
                        };
                        match self.try_infer_fast(body_inst) {
                            Ok(Some(b_ty)) => {
                                self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                                let abs = expr_ops::abstract_fvar1(
                                    &mut self.arena,
                                    &mut self.exprs,
                                    &mut self.stack,
                                    &mut self.dag_scratch,
                                    b_ty,
                                    nfid,
                                )?;
                                let res = self.exprs.mk_forall(&mut self.arena, name, bi, ty, abs)?;
                                self.store_infer_cache(e, res)?;
                                return Ok(DispatchOut::Return(VmVal::Word(res)));
                            }
                            Ok(None) => {}
                            Err(err) => {
                                let _ = self.lctx.pop_to(&mut self.arena, saved_lctx);
                                return Err(err);
                            }
                        }
                        *vm_depth += 1;
                        self.stack.push_arr(
                            &mut self.arena,
                            &[e, name, bi, ty, body, nfid, (saved_lctx << 2) | 2, F_INFER_LAM],
                        )?;
                        return Ok(DispatchOut::PushAndRun(VmTask::Infer(body_inst)));
                    }
                    *vm_depth += 1;
                    self.stack.push_arr(
                        &mut self.arena,
                        &[e, name, bi, ty, body, 0, 1, F_INFER_LAM],
                    )?;
                    return Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                        e: ty_ty,
                        unfold_delta: true,
                    }));
                }
                *vm_depth += 1;
                self.stack
                    .push_arr(&mut self.arena, &[e, name, bi, ty, body, 0, 0, F_INFER_LAM])?;
                Ok(DispatchOut::PushAndRun(VmTask::Infer(ty)))
            }
            ExprView::Forall { ty, body, .. } => {
                if *vm_depth >= MAX_VM_DEPTH {
                    return Err(ErrorKind::StackOverflow);
                }
                if matches!(self.exprs.view(&self.arena, body)?, ExprView::Forall { .. }) {
                    let mut count = 1u32;
                    let mut cur = body;
                    while let ExprView::Forall { body: nb, .. } =
                        self.exprs.view(&self.arena, cur)?
                    {
                        count = count.checked_add(1).ok_or(ErrorKind::StackOverflow)?;
                        cur = nb;
                    }
                    let inner_body = cur;
                    let saved_scratch = self.arena.mark();
                    let saved_lctx = self.lctx.len();
                    let tys_off = self.arena.alloc_scratch(count)?;
                    let lvls_off = self.arena.alloc_scratch(count)?;
                    let fexprs_off = self.arena.alloc_scratch(count)?;
                    let mut c = e;
                    let mut bi_idx = 0u32;
                    while bi_idx < count {
                        let ExprView::Forall {
                            ty: fty, body: fb, ..
                        } = self.exprs.view(&self.arena, c)?
                        else {
                            break;
                        };
                        self.arena.set(tys_off + bi_idx, fty)?;
                        c = fb;
                        bi_idx += 1;
                    }
                    return self.infer_forall_tel_advance(
                        e,
                        tys_off,
                        count,
                        0,
                        inner_body,
                        lvls_off,
                        fexprs_off,
                        saved_lctx,
                        saved_scratch,
                        vm_depth,
                    );
                }
                if let Some(ty_ty) = self.try_infer_fast(ty)? {
                    if let ExprView::Sort(l1_raw) = self.exprs.view(&self.arena, ty_ty)? {
                        let nl1 = level::normalize(
                            &mut self.arena,
                            &mut self.levels,
                            &mut self.stack,
                            l1_raw,
                        )?;
                        let saved_lctx = self.lctx.len();
                        let (nfid, fexpr) = self.lctx_fvar()?;
                        self.lctx.push(&mut self.arena, nfid, ty, SENTINEL)?;
                        let body_inst = match expr_ops::instantiate1(
                            &mut self.arena,
                            &mut self.exprs,
                            &mut self.stack,
                            &mut self.dag_scratch,
                            body,
                            fexpr,
                        ) {
                            Ok(v) => v,
                            Err(err) => {
                                let _ = self.lctx.pop_to(&mut self.arena, saved_lctx);
                                return Err(err);
                            }
                        };
                        match self.try_infer_fast(body_inst) {
                            Ok(Some(b_ty)) => {
                                if let ExprView::Sort(l2_raw) = self.exprs.view(&self.arena, b_ty)? {
                                    self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                                    let nl2 = level::normalize(
                                        &mut self.arena,
                                        &mut self.levels,
                                        &mut self.stack,
                                        l2_raw,
                                    )?;
                                    let im = level::mk_norm_imax_inner(
                                        &mut self.arena,
                                        &mut self.levels,
                                        nl1,
                                        nl2,
                                    )?;
                                    let res =
                                        self.exprs.mk_sort(&mut self.arena, &self.levels, im)?;
                                    self.store_infer_cache(e, res)?;
                                    return Ok(DispatchOut::Return(VmVal::Word(res)));
                                }
                                *vm_depth += 1;
                                self.stack.push_arr(
                                    &mut self.arena,
                                    &[e, ty, body, nfid, nl1, (saved_lctx << 2) | 3, F_INFER_FORALL],
                                )?;
                                return Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                                    e: b_ty,
                                    unfold_delta: true,
                                }));
                            }
                            Ok(None) => {}
                            Err(err) => {
                                let _ = self.lctx.pop_to(&mut self.arena, saved_lctx);
                                return Err(err);
                            }
                        }
                        *vm_depth += 1;
                        self.stack.push_arr(
                            &mut self.arena,
                            &[e, ty, body, nfid, nl1, (saved_lctx << 2) | 2, F_INFER_FORALL],
                        )?;
                        return Ok(DispatchOut::PushAndRun(VmTask::Infer(body_inst)));
                    }
                    *vm_depth += 1;
                    self.stack
                        .push_arr(&mut self.arena, &[e, ty, body, 0, 0, 1, F_INFER_FORALL])?;
                    return Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                        e: ty_ty,
                        unfold_delta: true,
                    }));
                }
                *vm_depth += 1;
                self.stack
                    .push_arr(&mut self.arena, &[e, ty, body, 0, 0, 0, F_INFER_FORALL])?;
                Ok(DispatchOut::PushAndRun(VmTask::Infer(ty)))
            }
            ExprView::Let { ty, val, body, .. } => {
                if *vm_depth >= MAX_VM_DEPTH {
                    return Err(ErrorKind::StackOverflow);
                }
                if matches!(self.exprs.view(&self.arena, body)?, ExprView::Let { .. }) {
                    let mut count = 1u32;
                    let mut cur = body;
                    while let ExprView::Let { body: nb, .. } = self.exprs.view(&self.arena, cur)? {
                        count = count.checked_add(1).ok_or(ErrorKind::StackOverflow)?;
                        cur = nb;
                    }
                    let inner_body = cur;
                    let saved_scratch = self.arena.mark();
                    let saved_lctx = self.lctx.len();
                    let lets_off = self
                        .arena
                        .alloc_scratch(count.checked_mul(2).ok_or(ErrorKind::ArenaOom)?)?;
                    let fids_vals_off = self
                        .arena
                        .alloc_scratch(count.checked_mul(3).ok_or(ErrorKind::ArenaOom)?)?;
                    let fexprs_off = self.arena.alloc_scratch(count)?;
                    let mut c = e;
                    let mut li = 0u32;
                    while li < count {
                        let ExprView::Let {
                            ty: lty,
                            val: lval,
                            body: lb,
                            ..
                        } = self.exprs.view(&self.arena, c)?
                        else {
                            break;
                        };
                        self.arena.set(lets_off + li * 2, lty)?;
                        self.arena.set(lets_off + li * 2 + 1, lval)?;
                        c = lb;
                        li += 1;
                    }
                    self.arena.set(fids_vals_off + 1, ty)?;
                    self.arena.set(fids_vals_off + 2, val)?;
                    *vm_depth += 1;
                    self.stack.push_arr(
                        &mut self.arena,
                        &[
                            e,
                            lets_off,
                            count,
                            0,
                            inner_body,
                            fids_vals_off,
                            fexprs_off,
                            saved_lctx << 3,
                            saved_scratch,
                            F_INFER_LET_TEL,
                        ],
                    )?;
                    return Ok(DispatchOut::PushAndRun(VmTask::Infer(ty)));
                }
                *vm_depth += 1;
                self.stack
                    .push_arr(&mut self.arena, &[e, ty, val, body, 0, 0, F_INFER_LET])?;
                Ok(DispatchOut::PushAndRun(VmTask::Infer(ty)))
            }
            ExprView::Proj { sname, idx, s } => {
                let Some(ind_entry) = self.env.lookup(&self.arena, sname)? else {
                    return Err(ErrorKind::InvalidProj);
                };
                let hdr = self.env.read_header(&self.arena, ind_entry)?;
                if hdr.kind != CONST_INDUCT {
                    return Err(ErrorKind::InvalidProj);
                }
                let ind = self.env.read_induct(&self.arena, ind_entry)?;
                if ind.is_rec
                    || ind.all_names_len != 1
                    || ind.ctors_len != 1
                    || ind.num_indices != 0
                {
                    return Err(ErrorKind::InvalidProj);
                }
                let ctor_name = self.arena.get(ind.ctors_off)?;
                let Some(ctor_entry) = self.env.lookup(&self.arena, ctor_name)? else {
                    return Err(ErrorKind::InvalidProj);
                };
                let ctor_hdr = self.env.read_header(&self.arena, ctor_entry)?;
                if ctor_hdr.kind != CONST_CTOR {
                    return Err(ErrorKind::InvalidProj);
                }
                let ctor = self.env.read_ctor(&self.arena, ctor_entry)?;
                if idx >= ctor.num_fields {
                    return Err(ErrorKind::InvalidProj);
                }
                if *vm_depth >= MAX_VM_DEPTH {
                    return Err(ErrorKind::StackOverflow);
                }
                *vm_depth += 1;
                let saved_scratch = self.arena.mark();
                self.stack.push_arr(
                    &mut self.arena,
                    &[
                        e,
                        sname,
                        idx,
                        s,
                        ind_entry,
                        ctor_entry,
                        0,
                        0,
                        0,
                        0,
                        saved_scratch,
                        F_INFER_PROJ,
                    ],
                )?;
                Ok(DispatchOut::PushAndRun(VmTask::Infer(s)))
            }
            _ => Err(ErrorKind::Other),
        }
    }

    fn dispatch_whnf(
        &mut self,
        e_orig: u32,
        unfold_delta: bool,
        vm_depth: &mut u32,
    ) -> Result<DispatchOut, ErrorKind> {
        // Fast O(1) irreducible checks (leaves + non-reducible Const/App heads) before touching caches!
        if self.is_whnf_irreducible(e_orig, unfold_delta)? {
            self.exprs_visited += 1;
            return Ok(DispatchOut::Return(VmVal::Word(e_orig)));
        }

        if let Some(hit) = self.lookup_whnf_cache(e_orig, unfold_delta)? {
            return Ok(DispatchOut::Return(VmVal::Word(hit)));
        }

        let saved_scratch = self.arena.mark();
        self.whnf_loop(e_orig, e_orig, unfold_delta, 0, saved_scratch, vm_depth)
    }

    #[allow(clippy::too_many_arguments)]
    fn whnf_loop(
        &mut self,
        e_orig: u32,
        mut e: u32,
        unfold_delta: bool,
        mut steps: u32,
        saved_scratch: u32,
        vm_depth: &mut u32,
    ) -> Result<DispatchOut, ErrorKind> {
        let delta_bit = u32::from(unfold_delta);
        loop {
            self.arena.reset(saved_scratch);
            steps += 1;
            if steps > MAX_WHNF_STEPS {
                return Err(ErrorKind::WhnfLimit);
            }
            self.exprs_visited += 1;

            match self.exprs.view(&self.arena, e)? {
                ExprView::BVar(_)
                | ExprView::Sort(_)
                | ExprView::Lam { .. }
                | ExprView::Forall { .. }
                | ExprView::LitNat(_)
                | ExprView::LitStr(_) => {
                    return self.finish_whnf(e_orig, unfold_delta, e, saved_scratch);
                }
                ExprView::FVar(fid) => {
                    if let Some((_, val)) = self.lctx.get(&self.arena, fid)? {
                        if val != SENTINEL {
                            e = val;
                            continue;
                        }
                    }
                    return self.finish_whnf(e_orig, unfold_delta, e, saved_scratch);
                }
                ExprView::Let { val, body, .. } => {
                    e = expr_ops::instantiate1(
                        &mut self.arena,
                        &mut self.exprs,
                        &mut self.stack,
                &mut self.dag_scratch,
                        body,
                        val,
                    )?;
                    continue;
                }
                ExprView::Proj { sname, idx, s } => {
                    if *vm_depth >= MAX_VM_DEPTH {
                        return Err(ErrorKind::StackOverflow);
                    }
                    *vm_depth += 1;
                    self.stack.push_arr(
                        &mut self.arena,
                        &[
                            e_orig,
                            e,
                            delta_bit | (W_PROJ << 4),
                            steps,
                            saved_scratch,
                            0,
                            0,
                            sname,
                            idx,
                            0,
                            0,
                            F_WHNF,
                        ],
                    )?;
                    return Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                        e: s,
                        unfold_delta: true,
                    }));
                }
                ExprView::Const { .. } => {
                    if unfold_delta {
                        if let Some(unfolded) = self.unfold_const_expr(e)? {
                            e = unfolded;
                            continue;
                        }
                    }
                    return self.finish_whnf(e_orig, unfold_delta, e, saved_scratch);
                }
                ExprView::App { .. } => {
                    let (head, args_off, args_len) =
                        expr_ops::collect_app_spine(&mut self.arena, &self.exprs, e)?;
                    // Fast inline beta-reduction if head is already a Lam
                    if matches!(self.exprs.view(&self.arena, head)?, ExprView::Lam { .. }) {
                        e = self.beta_reduce_spine(head, args_off, args_len)?;
                        continue;
                    }
                    // If head can reduce via whnf_core (Let, Proj, FVar with val)
                    let head_needs_whnf_core = match self.exprs.view(&self.arena, head)? {
                        ExprView::Let { .. } | ExprView::Proj { .. } => true,
                        ExprView::FVar(fid) => {
                            matches!(self.lctx.get(&self.arena, fid)?, Some((_, v)) if v != SENTINEL)
                        }
                        _ => false,
                    };
                    if head_needs_whnf_core {
                        if *vm_depth >= MAX_VM_DEPTH {
                            return Err(ErrorKind::StackOverflow);
                        }
                        *vm_depth += 1;
                        self.stack.push_arr(
                            &mut self.arena,
                            &[
                                e_orig,
                                e,
                                delta_bit | (W_APP_HEAD << 4),
                                steps,
                                saved_scratch,
                                args_off,
                                args_len,
                                head,
                                0,
                                0,
                                0,
                                F_WHNF,
                            ],
                        )?;
                        return Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                            e: head,
                            unfold_delta: false,
                        }));
                    }
                    // Otherwise head is already in whnf_core; inspect Const rules!
                    match self.whnf_app_const_head(
                        e_orig,
                        e,
                        unfold_delta,
                        steps,
                        saved_scratch,
                        head,
                        args_off,
                        args_len,
                        vm_depth,
                    )? {
                        WhnfAppStep::Continue(next_e) => {
                            e = next_e;
                            continue;
                        }
                        WhnfAppStep::Done(out) => return Ok(out),
                    }
                }
            }
        }
    }

    fn beta_reduce_spine(
        &mut self,
        head_lam: u32,
        args_off: u32,
        args_len: u32,
    ) -> Result<u32, ErrorKind> {
        let mut cur = head_lam;
        let mut consumed = 0u32;
        while consumed < args_len {
            if let ExprView::Lam { body, .. } = self.exprs.view(&self.arena, cur)? {
                cur = body;
                consumed += 1;
            } else {
                break;
            }
        }
        // Fuse top-level `Let` zeta-reduction directly into the beta substitution pass so we
        // skip instantiating the discarded `Let` type and avoid a second full body traversal!
        if matches!(self.exprs.view(&self.arena, cur)?, ExprView::Let { .. }) {
            let mut n_lets = 0u32;
            let mut scan = cur;
            while let ExprView::Let { body, .. } = self.exprs.view(&self.arena, scan)? {
                n_lets = n_lets.checked_add(1).ok_or(ErrorKind::StackOverflow)?;
                scan = body;
            }
            let total_sub = consumed.checked_add(n_lets).ok_or(ErrorKind::ArenaOom)?;
            let mark = self.arena.mark();
            let inst_res = (|| -> Result<u32, ErrorKind> {
                let sub_off = self.arena.alloc_scratch(total_sub)?;
                if consumed > 0 {
                    self.arena.copy_within_words(args_off, sub_off, consumed)?;
                }
                let mut cur_n = consumed;
                while let ExprView::Let { val, body, .. } = self.exprs.view(&self.arena, cur)? {
                    let val_inst = expr_ops::instantiate_many_rev(
                        &mut self.arena,
                        &mut self.exprs,
                        &mut self.stack,
                        &mut self.dag_scratch,
                        val,
                        sub_off,
                        cur_n,
                    )?;
                    self.arena.set(sub_off + cur_n, val_inst)?;
                    cur_n += 1;
                    cur = body;
                }
                expr_ops::instantiate_many_rev(
                    &mut self.arena,
                    &mut self.exprs,
                    &mut self.stack,
                    &mut self.dag_scratch,
                    cur,
                    sub_off,
                    cur_n,
                )
            })();
            self.arena.reset(mark);
            let inst = inst_res?;
            return self.exprs.mk_apps_arena(
                &mut self.arena,
                inst,
                args_off + consumed,
                args_len - consumed,
            );
        }
        let inst = expr_ops::instantiate_many_rev(
            &mut self.arena,
            &mut self.exprs,
            &mut self.stack,
            &mut self.dag_scratch,
            cur,
            args_off,
            consumed,
        )?;
        self.exprs.mk_apps_arena(
            &mut self.arena,
            inst,
            args_off + consumed,
            args_len - consumed,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn whnf_app_const_head(
        &mut self,
        e_orig: u32,
        e: u32,
        unfold_delta: bool,
        steps: u32,
        saved_scratch: u32,
        head: u32,
        args_off: u32,
        args_len: u32,
        vm_depth: &mut u32,
    ) -> Result<WhnfAppStep, ErrorKind> {
        let ExprView::Const {
            name,
            ls_off,
            ls_len,
        } = self.exprs.view(&self.arena, head)?
        else {
            return Ok(WhnfAppStep::Done(self.finish_whnf(
                e_orig,
                unfold_delta,
                e,
                saved_scratch,
            )?));
        };
        let delta_bit = u32::from(unfold_delta);

        // 1. Quot.lift (MUST require Quot initialized AND head is genuine CONST_QUOT/LIFT!)
        if self.quot_initialized && name == self.nm_quot_lift && args_len >= 6 {
            let is_real_quot_lift = if let Some(q_entry) = self.env.lookup(&self.arena, name)? {
                let qh = self.env.read_header(&self.arena, q_entry)?;
                qh.kind == CONST_QUOT && ((qh.flags >> 8) & 3) == QUOT_KIND_LIFT
            } else {
                false
            };
            if is_real_quot_lift {
                if *vm_depth >= MAX_VM_DEPTH {
                    return Err(ErrorKind::StackOverflow);
                }
                *vm_depth += 1;
                let major = self.arena.get(args_off + 5)?;
                self.stack.push_arr(
                    &mut self.arena,
                    &[
                        e_orig,
                        e,
                        delta_bit | (W_QUOT_LIFT << 4),
                        steps,
                        saved_scratch,
                        args_off,
                        args_len,
                        head,
                        0,
                        0,
                        0,
                        F_WHNF,
                    ],
                )?;
                return Ok(WhnfAppStep::Done(DispatchOut::PushAndRun(VmTask::Whnf {
                    e: major,
                    unfold_delta: true,
                })));
            }
        }

        // 2. Nat.succ (LitNat) — require genuine Nat.succ ctor
        if name == self.nm_nat_succ && args_len == 1 {
            let is_real_nat_succ = if let Some(s_entry) = self.env.lookup(&self.arena, name)? {
                self.env.read_header(&self.arena, s_entry)?.kind == CONST_CTOR
            } else {
                false
            };
            if is_real_nat_succ {
                if *vm_depth >= MAX_VM_DEPTH {
                    return Err(ErrorKind::StackOverflow);
                }
                *vm_depth += 1;
                let arg0 = self.arena.get(args_off)?;
                self.stack.push_arr(
                    &mut self.arena,
                    &[
                        e_orig,
                        e,
                        delta_bit | (W_NAT_SUCC << 4),
                        steps,
                        saved_scratch,
                        args_off,
                        args_len,
                        head,
                        0,
                        0,
                        0,
                        F_WHNF,
                    ],
                )?;
                return Ok(WhnfAppStep::Done(DispatchOut::PushAndRun(VmTask::Whnf {
                    e: arg0,
                    unfold_delta: true,
                })));
            }
        }

        // 3. Binary Nat literal ops — require Nat inductive & op declared in env
        if args_len == 2 && self.is_nat_bin_op(name) {
            let nat_ready = if let Some(n_entry) = self.env.lookup(&self.arena, self.nm_nat)? {
                self.env.read_header(&self.arena, n_entry)?.kind == CONST_INDUCT
                    && self.env.contains(&self.arena, name)?
            } else {
                false
            };
            if nat_ready {
                if *vm_depth >= MAX_VM_DEPTH {
                    return Err(ErrorKind::StackOverflow);
                }
                *vm_depth += 1;
                let arg0 = self.arena.get(args_off)?;
                self.stack.push_arr(
                    &mut self.arena,
                    &[
                        e_orig,
                        e,
                        delta_bit | (W_NAT_BIN_0 << 4),
                        steps,
                        saved_scratch,
                        args_off,
                        args_len,
                        head,
                        name,
                        0,
                        0,
                        F_WHNF,
                    ],
                )?;
                return Ok(WhnfAppStep::Done(DispatchOut::PushAndRun(
                    VmTask::EvalNatLit(arg0),
                )));
            }
        }

        // 4. Recursor iota / K-like reduction + 5. Delta unfolding (single env.lookup!)
        let _ = (ls_off, ls_len);
        if let Some(entry_off) = self.env.lookup(&self.arena, name)? {
            let hdr = self.env.read_header(&self.arena, entry_off)?;
            if hdr.kind == CONST_REC {
                let rec = self.env.read_rec(&self.arena, entry_off)?;
                let major_idx = rec
                    .num_params
                    .saturating_add(rec.num_motives)
                    .saturating_add(rec.num_minors)
                    .saturating_add(rec.num_indices);
                if args_len > major_idx {
                    if *vm_depth >= MAX_VM_DEPTH {
                        return Err(ErrorKind::StackOverflow);
                    }
                    *vm_depth += 1;
                    let major_arg = self.arena.get(args_off + major_idx)?;
                    self.stack.push_arr(
                        &mut self.arena,
                        &[
                            e_orig,
                            e,
                            delta_bit | (W_REC_MAJOR << 4),
                            steps,
                            saved_scratch,
                            args_off,
                            args_len,
                            entry_off,
                            head,
                            0,
                            0,
                            F_WHNF,
                        ],
                    )?;
                    return Ok(WhnfAppStep::Done(DispatchOut::PushAndRun(VmTask::Whnf {
                        e: major_arg,
                        unfold_delta: true,
                    })));
                }
            } else if unfold_delta && hdr.kind == CONST_DEF {
                if let Some(unfolded) = self.unfold_const_expr(head)? {
                    let next_e =
                        if matches!(self.exprs.view(&self.arena, unfolded)?, ExprView::Lam { .. }) {
                            self.beta_reduce_spine(unfolded, args_off, args_len)?
                        } else {
                            self.exprs
                                .mk_apps_arena(&mut self.arena, unfolded, args_off, args_len)?
                        };
                    return Ok(WhnfAppStep::Continue(next_e));
                }
            }
        }
        Ok(WhnfAppStep::Done(self.finish_whnf(
            e_orig,
            unfold_delta,
            e,
            saved_scratch,
        )?))
    }

    #[allow(clippy::too_many_arguments)]
    fn whnf_app_try_delta_or_finish(
        &mut self,
        e_orig: u32,
        e: u32,
        unfold_delta: bool,
        steps: u32,
        saved_scratch: u32,
        head: u32,
        args_off: u32,
        args_len: u32,
        vm_depth: &mut u32,
    ) -> Result<DispatchOut, ErrorKind> {
        if unfold_delta {
            if let Some(unfolded) = self.unfold_const_expr(head)? {
                let next_e = if matches!(self.exprs.view(&self.arena, unfolded)?, ExprView::Lam { .. }) {
                    self.beta_reduce_spine(unfolded, args_off, args_len)?
                } else {
                    self.exprs
                        .mk_apps_arena(&mut self.arena, unfolded, args_off, args_len)?
                };
                return self.whnf_loop(e_orig, next_e, unfold_delta, steps, saved_scratch, vm_depth);
            }
        }
        self.finish_whnf(e_orig, unfold_delta, e, saved_scratch)
    }

    fn finish_whnf(
        &mut self,
        e_orig: u32,
        unfold_delta: bool,
        res: u32,
        saved_scratch: u32,
    ) -> Result<DispatchOut, ErrorKind> {
        self.arena.reset(saved_scratch);
        self.store_whnf_cache(e_orig, unfold_delta, res)?;
        Ok(DispatchOut::Return(VmVal::Word(res)))
    }

    #[allow(clippy::too_many_arguments)]
    #[cold]
    #[inline(never)]
    fn finish_rec_ctor_step(
        &mut self,
        e_orig: u32,
        e: u32,
        unfold_delta: bool,
        steps: u32,
        saved_scratch: u32,
        args_off: u32,
        args_len: u32,
        rec_entry: u32,
        head: u32,
        major: u32,
        vm_depth: &mut u32,
    ) -> Result<DispatchOut, ErrorKind> {
        let rec = self.env.read_rec(&self.arena, rec_entry)?;
        let ExprView::Const {
            name: head_name,
            ls_off,
            ls_len,
        } = self.exprs.view(&self.arena, head)?
        else {
            return self.finish_whnf(e_orig, unfold_delta, e, saved_scratch);
        };
        let prefix_len = rec.num_params + rec.num_motives + rec.num_minors;
        let major_idx = prefix_len + rec.num_indices;

        let m2 = self.arena.mark();
        let reduced_opt = (|| -> Result<Option<u32>, ErrorKind> {
            let (ctor_name, fields_off, fields_len) = match self.exprs.view(&self.arena, major)? {
                ExprView::LitNat(sidx) => {
                    let Some(v) =
                        BigNatSlice::from_interned_str(&mut self.arena, &self.pool, sidx)?
                    else {
                        return Ok(None);
                    };
                    if v.is_zero() {
                        (self.nm_nat_zero, 0, 0)
                    } else {
                        let Some(prev) = BigNatSlice::pred(&mut self.arena, v)? else {
                            return Ok(None);
                        };
                        let prev_sid =
                            BigNatSlice::to_interned_str(&mut self.arena, &mut self.pool, prev)?;
                        let prev_e = self.exprs.mk_lit_nat_sid(&mut self.arena, prev_sid)?;
                        let fo = self.arena.alloc_scratch(1)?;
                        self.arena.set(fo, prev_e)?;
                        (self.nm_nat_succ, fo, 1)
                    }
                }
                ExprView::LitStr(sidx) if rec.ind_name == self.nm_string => {
                    let Some(exp) = self.expand_lit_str(sidx)? else {
                        return Ok(None);
                    };
                    let (_, margs_off, margs_len) =
                        expr_ops::collect_app_spine(&mut self.arena, &self.exprs, exp)?;
                    (self.nm_string_mk, margs_off, margs_len)
                }
                _ => {
                    let (mhead, margs_off, margs_len) =
                        expr_ops::collect_app_spine(&mut self.arena, &self.exprs, major)?;
                    let ExprView::Const { name, .. } = self.exprs.view(&self.arena, mhead)? else {
                        return Ok(None);
                    };
                    let Some(c_entry) = self.env.lookup(&self.arena, name)? else {
                        return Ok(None);
                    };
                    let c_hdr = self.env.read_header(&self.arena, c_entry)?;
                    if c_hdr.kind != CONST_CTOR {
                        return Ok(None);
                    }
                    let c = self.env.read_ctor(&self.arena, c_entry)?;
                    if margs_len != c.num_params + c.num_fields {
                        return Ok(None);
                    }
                    (name, margs_off + c.num_params, c.num_fields)
                }
            };

            // Find matching rule
            let mut found_rule = None;
            let mut ri = 0u32;
            while ri < rec.rules_len {
                let rule = self.env.read_rec_rule(&self.arena, rec.rules_off, ri)?;
                if rule.ctor_name == ctor_name {
                    found_rule = Some(rule);
                    break;
                }
                ri += 1;
            }
            let Some(rule) = found_rule else {
                return Ok(None);
            };
            if fields_len != rule.num_fields {
                return Ok(None);
            }
            let rhs = expr_ops::subst_expr_levels(
                &mut self.arena,
                &mut self.levels,
                &mut self.exprs,
                &mut self.stack,
                &mut self.dag_scratch,
                rule.rhs,
                rec.lparams_off,
                rec.lparams_len,
                ls_off,
                ls_len,
            )?;
            let extra_len = args_len - major_idx - 1;
            let total_args = prefix_len
                .checked_add(fields_len)
                .and_then(|v| v.checked_add(extra_len))
                .ok_or(ErrorKind::ArenaOom)?;
            let rec_args_off = self.arena.alloc_scratch(total_args)?;
            if prefix_len > 0 {
                self.arena
                    .copy_within_words(args_off, rec_args_off, prefix_len)?;
            }
            if fields_len > 0 {
                self.arena
                    .copy_within_words(fields_off, rec_args_off + prefix_len, fields_len)?;
            }
            if extra_len > 0 {
                self.arena.copy_within_words(
                    args_off + major_idx + 1,
                    rec_args_off + prefix_len + fields_len,
                    extra_len,
                )?;
            }
            let reduced = self.beta_reduce_spine(rhs, rec_args_off, total_args)?;
            Ok(Some(reduced))
        })();
        self.arena.reset(m2);

        if let Some(red) = reduced_opt? {
            return self.whnf_loop(e_orig, red, unfold_delta, steps, saved_scratch, vm_depth);
        }

        // Lean 4 `to_cnstr_when_structure`: if major is not a constructor but target inductive
        // is a non-Prop structure (1 ctor, non-recursive, 0 indices, single inductive), expand
        // `major` via `Proj(ind, 0..num_fields, major)` once we verify its non-Prop structure type!
        let major_can_struct_eta = !matches!(
            self.exprs.view(&self.arena, major)?,
            ExprView::Sort(_)
                | ExprView::Forall { .. }
                | ExprView::Lam { .. }
                | ExprView::LitNat(_)
                | ExprView::LitStr(_)
        );
        if major_can_struct_eta {
            if let Some(ind_entry) = self.env.lookup(&self.arena, rec.ind_name)? {
                let ih = self.env.read_header(&self.arena, ind_entry)?;
                if ih.kind == CONST_INDUCT {
                    let ind = self.env.read_induct(&self.arena, ind_entry)?;
                    if ind.all_names_len == 1
                        && !ind.is_rec
                        && ind.num_indices == 0
                        && ind.ctors_len == 1
                        && !ind.is_prop
                    {
                        if *vm_depth >= MAX_VM_DEPTH {
                            return Err(ErrorKind::StackOverflow);
                        }
                        *vm_depth += 1;
                        let delta_bit = u32::from(unfold_delta);
                        self.stack.push_arr(
                            &mut self.arena,
                            &[
                                e_orig,
                                e,
                                delta_bit | (W_REC_SETA_INFER << 4),
                                steps,
                                saved_scratch,
                                args_off,
                                args_len,
                                rec_entry,
                                head,
                                major,
                                ind_entry,
                                F_WHNF,
                            ],
                        )?;
                        return Ok(DispatchOut::PushAndRun(VmTask::Infer(major)));
                    }
                }
            }
        }

        let _ = head_name;
        self.whnf_app_try_delta_or_finish(
            e_orig,
            e,
            unfold_delta,
            steps,
            saved_scratch,
            head,
            args_off,
            args_len,
            vm_depth,
        )
    }

    // -----------------------------------------------------------------------
    // DefEq Dispatch & Transitions
    // -----------------------------------------------------------------------

    fn dispatch_defeq(
        &mut self,
        a: u32,
        b: u32,
        vm_depth: &mut u32,
    ) -> Result<DispatchOut, ErrorKind> {
        if let Some(res) = self.defeq_fast_path(a, b)? {
            return Ok(DispatchOut::Return(VmVal::Word(u32::from(res))));
        }
        let lctx_h = self.pair_lctx_hash(a, b)?;
        if let Some(cached) =
            self.defeq_memo
                .lookup_defeq(&mut self.arena, a, b, lctx_h, self.env_epoch)?
        {
            return Ok(DispatchOut::Return(VmVal::Word(u32::from(cached))));
        }
        let saved_scratch = self.arena.mark();
        let a_ready = self.is_whnf_irreducible(a, false)?;
        let b_ready = self.is_whnf_irreducible(b, false)?;
        if a_ready && b_ready {
            return self.defeq_after_whnf_core(a, b, a, b, 0, saved_scratch, vm_depth);
        }
        if *vm_depth >= MAX_VM_DEPTH {
            return Err(ErrorKind::StackOverflow);
        }
        *vm_depth += 1;
        if a_ready {
            self.stack.push_arr(
                &mut self.arena,
                &[a, b, a, b, DE_WHNF_B, 0, saved_scratch, 0, 0, 0, 0, 0, F_DEFEQ],
            )?;
            return Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                e: b,
                unfold_delta: false,
            }));
        }
        self.stack.push_arr(
            &mut self.arena,
            &[a, b, a, b, DE_WHNF_A, 0, saved_scratch, 0, 0, 0, 0, 0, F_DEFEQ],
        )?;
        Ok(DispatchOut::PushAndRun(VmTask::Whnf {
            e: a,
            unfold_delta: false,
        }))
    }

    #[allow(clippy::too_many_arguments)]
    fn defeq_after_whnf_core(
        &mut self,
        a_orig: u32,
        b_orig: u32,
        t: u32,
        s: u32,
        delta_steps: u32,
        saved_scratch: u32,
        vm_depth: &mut u32,
    ) -> Result<DispatchOut, ErrorKind> {
        if t == s {
            return self.finish_defeq(a_orig, b_orig, saved_scratch, true);
        }
        if !self.can_skip_proof_irrel(t)? && !self.can_skip_proof_irrel(s)? {
            return self.push_defeq_and_run(
                a_orig,
                b_orig,
                t,
                s,
                DE_PI_INFER_T,
                delta_steps,
                saved_scratch,
                0,
                0,
                0,
                0,
                0,
                VmTask::Infer(t),
                vm_depth,
            );
        }
        self.defeq_lazy_delta_step(a_orig, b_orig, t, s, delta_steps, saved_scratch, vm_depth)
    }

    fn finish_defeq(
        &mut self,
        a_orig: u32,
        b_orig: u32,
        saved_scratch: u32,
        res: bool,
    ) -> Result<DispatchOut, ErrorKind> {
        self.arena.reset(saved_scratch);
        let lctx_h = self.pair_lctx_hash(a_orig, b_orig)?;
        self.defeq_memo
            .insert_defeq(&mut self.arena, a_orig, b_orig, lctx_h, self.env_epoch, res)?;
        Ok(DispatchOut::Return(VmVal::Word(u32::from(res))))
    }

    #[allow(clippy::too_many_arguments)]
    fn push_defeq_and_run(
        &mut self,
        a_orig: u32,
        b_orig: u32,
        t: u32,
        s: u32,
        sf: u32,
        delta_steps: u32,
        saved_scratch: u32,
        e0: u32,
        e1: u32,
        e2: u32,
        e3: u32,
        e4: u32,
        child: VmTask,
        vm_depth: &mut u32,
    ) -> Result<DispatchOut, ErrorKind> {
        if *vm_depth >= MAX_VM_DEPTH {
            return Err(ErrorKind::StackOverflow);
        }
        *vm_depth += 1;
        self.stack.push_arr(
            &mut self.arena,
            &[
                a_orig,
                b_orig,
                t,
                s,
                sf,
                delta_steps,
                saved_scratch,
                e0,
                e1,
                e2,
                e3,
                e4,
                F_DEFEQ,
            ],
        )?;
        Ok(DispatchOut::PushAndRun(child))
    }

    #[allow(clippy::too_many_arguments)]
    fn defeq_lazy_delta_step(
        &mut self,
        a_orig: u32,
        b_orig: u32,
        t: u32,
        s: u32,
        delta_steps: u32,
        saved_scratch: u32,
        vm_depth: &mut u32,
    ) -> Result<DispatchOut, ErrorKind> {
        self.arena.reset(saved_scratch);
        if t == s {
            return self.finish_defeq(a_orig, b_orig, saved_scratch, true);
        }
        // Quick structural checks
        match (
            self.exprs.view(&self.arena, t)?,
            self.exprs.view(&self.arena, s)?,
        ) {
            (ExprView::Sort(l1), ExprView::Sort(l2)) => {
                let eq = level::level_eq(&mut self.arena, &mut self.levels, &mut self.stack, l1, l2)?;
                return self.finish_defeq(a_orig, b_orig, saved_scratch, eq);
            }
            (ExprView::LitNat(i1), ExprView::LitNat(i2)) => {
                return self.finish_defeq(a_orig, b_orig, saved_scratch, i1 == i2);
            }
            (ExprView::LitStr(i1), ExprView::LitStr(i2)) => {
                return self.finish_defeq(a_orig, b_orig, saved_scratch, i1 == i2);
            }
            (
                ExprView::Forall {
                    ty: ty1, body: b1, ..
                },
                ExprView::Forall {
                    ty: ty2, body: b2, ..
                },
            ) => {
                if matches!(
                    (
                        self.exprs.view(&self.arena, b1)?,
                        self.exprs.view(&self.arena, b2)?
                    ),
                    (ExprView::Forall { .. }, ExprView::Forall { .. })
                ) {
                    return self.defeq_start_binder_tel(
                        a_orig,
                        b_orig,
                        t,
                        s,
                        true,
                        delta_steps,
                        saved_scratch,
                        vm_depth,
                    );
                }
                return self.push_defeq_and_run(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    DE_BINDER_DOM,
                    delta_steps,
                    saved_scratch,
                    ty1,
                    b1,
                    b2,
                    0,
                    0,
                    VmTask::DefEq { a: ty1, b: ty2 },
                    vm_depth,
                );
            }
            (
                ExprView::Lam {
                    ty: ty1, body: b1, ..
                },
                ExprView::Lam {
                    ty: ty2, body: b2, ..
                },
            ) => {
                if matches!(
                    (
                        self.exprs.view(&self.arena, b1)?,
                        self.exprs.view(&self.arena, b2)?
                    ),
                    (ExprView::Lam { .. }, ExprView::Lam { .. })
                ) {
                    return self.defeq_start_binder_tel(
                        a_orig,
                        b_orig,
                        t,
                        s,
                        false,
                        delta_steps,
                        saved_scratch,
                        vm_depth,
                    );
                }
                return self.push_defeq_and_run(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    DE_BINDER_DOM,
                    delta_steps,
                    saved_scratch,
                    ty1,
                    b1,
                    b2,
                    0,
                    0,
                    VmTask::DefEq { a: ty1, b: ty2 },
                    vm_depth,
                );
            }
            _ => {}
        }

        let (ht, pt) = self.head_and_delta_priority(t)?;
        let (hs, ps) = self.head_and_delta_priority(s)?;
        match (pt, ps) {
            (None, None) => {
                self.defeq_structural_step(a_orig, b_orig, t, s, delta_steps, saved_scratch, vm_depth)
            }
            (Some(_), None) => {
                if delta_steps >= MAX_WHNF_STEPS {
                    return Err(ErrorKind::WhnfLimit);
                }
                if let Some(nt) = self.unfold_head_once(t)? {
                    self.push_defeq_and_run(
                        a_orig,
                        b_orig,
                        t,
                        s,
                        DE_DELTA_T,
                        delta_steps + 1,
                        saved_scratch,
                        0,
                        0,
                        0,
                        0,
                        0,
                        VmTask::Whnf {
                            e: nt,
                            unfold_delta: false,
                        },
                        vm_depth,
                    )
                } else {
                    self.defeq_structural_step(
                        a_orig,
                        b_orig,
                        t,
                        s,
                        delta_steps,
                        saved_scratch,
                        vm_depth,
                    )
                }
            }
            (None, Some(_)) => {
                if delta_steps >= MAX_WHNF_STEPS {
                    return Err(ErrorKind::WhnfLimit);
                }
                if let Some(ns) = self.unfold_head_once(s)? {
                    self.push_defeq_and_run(
                        a_orig,
                        b_orig,
                        t,
                        s,
                        DE_DELTA_S,
                        delta_steps + 1,
                        saved_scratch,
                        0,
                        0,
                        0,
                        0,
                        0,
                        VmTask::Whnf {
                            e: ns,
                            unfold_delta: false,
                        },
                        vm_depth,
                    )
                } else {
                    self.defeq_structural_step(
                        a_orig,
                        b_orig,
                        t,
                        s,
                        delta_steps,
                        saved_scratch,
                        vm_depth,
                    )
                }
            }
            (Some(p1), Some(p2)) => {
                // Only collect spines when both heads are actually the same constant!
                if self.same_const_head(ht, hs)? {
                    if t == ht && s == hs {
                        return self.finish_defeq(a_orig, b_orig, saved_scratch, true);
                    }
                    let (_, at_off, at_len) =
                        expr_ops::collect_app_spine(&mut self.arena, &self.exprs, t)?;
                    let (_, as_off, as_len) =
                        expr_ops::collect_app_spine(&mut self.arena, &self.exprs, s)?;
                    if at_len == as_len {
                        if at_len == 0 {
                            return self.finish_defeq(a_orig, b_orig, saved_scratch, true);
                        }
                        let a0 = self.arena.get(at_off)?;
                        let b0 = self.arena.get(as_off)?;
                        return self.push_defeq_and_run(
                            a_orig,
                            b_orig,
                            t,
                            s,
                            DE_DELTA_SAME_ARG,
                            delta_steps,
                            saved_scratch,
                            at_off,
                            as_off,
                            at_len,
                            0,
                            0,
                            VmTask::DefEq { a: a0, b: b0 },
                            vm_depth,
                        );
                    }
                    self.arena.reset(saved_scratch);
                }
                self.defeq_unfold_by_prio(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    p1,
                    p2,
                    delta_steps,
                    saved_scratch,
                    vm_depth,
                )
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn defeq_unfold_by_prio(
        &mut self,
        a_orig: u32,
        b_orig: u32,
        t: u32,
        s: u32,
        p1: (u8, u32),
        p2: (u8, u32),
        delta_steps: u32,
        saved_scratch: u32,
        vm_depth: &mut u32,
    ) -> Result<DispatchOut, ErrorKind> {
        if delta_steps >= MAX_WHNF_STEPS {
            return Err(ErrorKind::WhnfLimit);
        }
        if p1 > p2 {
            if let Some(nt) = self.unfold_head_once(t)? {
                return self.push_defeq_and_run(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    DE_DELTA_T,
                    delta_steps + 1,
                    saved_scratch,
                    0,
                    0,
                    0,
                    0,
                    0,
                    VmTask::Whnf {
                        e: nt,
                        unfold_delta: false,
                    },
                    vm_depth,
                );
            }
        } else if p2 > p1 {
            if let Some(ns) = self.unfold_head_once(s)? {
                return self.push_defeq_and_run(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    DE_DELTA_S,
                    delta_steps + 1,
                    saved_scratch,
                    0,
                    0,
                    0,
                    0,
                    0,
                    VmTask::Whnf {
                        e: ns,
                        unfold_delta: false,
                    },
                    vm_depth,
                );
            }
        } else {
            let nt_opt = self.unfold_head_once(t)?;
            let ns_opt = self.unfold_head_once(s)?;
            match (nt_opt, ns_opt) {
                (Some(nt), Some(ns)) => {
                    return self.push_defeq_and_run(
                        a_orig,
                        b_orig,
                        t,
                        s,
                        DE_DELTA_BOTH_T,
                        delta_steps + 1,
                        saved_scratch,
                        ns,
                        0,
                        0,
                        0,
                        0,
                        VmTask::Whnf {
                            e: nt,
                            unfold_delta: false,
                        },
                        vm_depth,
                    );
                }
                (Some(nt), None) => {
                    return self.push_defeq_and_run(
                        a_orig,
                        b_orig,
                        t,
                        s,
                        DE_DELTA_T,
                        delta_steps + 1,
                        saved_scratch,
                        0,
                        0,
                        0,
                        0,
                        0,
                        VmTask::Whnf {
                            e: nt,
                            unfold_delta: false,
                        },
                        vm_depth,
                    );
                }
                (None, Some(ns)) => {
                    return self.push_defeq_and_run(
                        a_orig,
                        b_orig,
                        t,
                        s,
                        DE_DELTA_S,
                        delta_steps + 1,
                        saved_scratch,
                        0,
                        0,
                        0,
                        0,
                        0,
                        VmTask::Whnf {
                            e: ns,
                            unfold_delta: false,
                        },
                        vm_depth,
                    );
                }
                (None, None) => {}
            }
        }
        self.defeq_structural_step(a_orig, b_orig, t, s, delta_steps, saved_scratch, vm_depth)
    }

    #[allow(clippy::too_many_arguments)]
    fn defeq_structural_step(
        &mut self,
        a_orig: u32,
        b_orig: u32,
        t: u32,
        s: u32,
        delta_steps: u32,
        saved_scratch: u32,
        vm_depth: &mut u32,
    ) -> Result<DispatchOut, ErrorKind> {
        self.arena.reset(saved_scratch);
        if t == s {
            return self.finish_defeq(a_orig, b_orig, saved_scratch, true);
        }
        // Nat literal vs Nat.zero / Nat.succ
        if self.is_nat_lit_or_ctor(t)? && self.is_nat_lit_or_ctor(s)? {
            return self.push_defeq_and_run(
                a_orig,
                b_orig,
                t,
                s,
                DE_NAT_0,
                delta_steps,
                saved_scratch,
                0,
                0,
                0,
                0,
                0,
                VmTask::EvalNatLit(t),
                vm_depth,
            );
        }
        self.defeq_structural_after_nat(a_orig, b_orig, t, s, delta_steps, saved_scratch, vm_depth)
    }

    #[allow(clippy::too_many_arguments)]
    fn defeq_structural_after_nat(
        &mut self,
        a_orig: u32,
        b_orig: u32,
        t: u32,
        s: u32,
        delta_steps: u32,
        saved_scratch: u32,
        vm_depth: &mut u32,
    ) -> Result<DispatchOut, ErrorKind> {
        self.arena.reset(saved_scratch);
        // String literal vs String.mk
        if let ExprView::LitStr(sidx) = self.exprs.view(&self.arena, t)? {
            if let Some(exp) = self.expand_lit_str(sidx)? {
                return self.push_defeq_and_run(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    DE_TAIL_RETURN,
                    delta_steps,
                    saved_scratch,
                    0,
                    0,
                    0,
                    0,
                    0,
                    VmTask::DefEq { a: exp, b: s },
                    vm_depth,
                );
            }
        }
        if let ExprView::LitStr(sidx) = self.exprs.view(&self.arena, s)? {
            if let Some(exp) = self.expand_lit_str(sidx)? {
                return self.push_defeq_and_run(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    DE_TAIL_RETURN,
                    delta_steps,
                    saved_scratch,
                    0,
                    0,
                    0,
                    0,
                    0,
                    VmTask::DefEq { a: t, b: exp },
                    vm_depth,
                );
            }
        }

        // Lam Eta: Lam vs non-Lam
        match (
            self.exprs.view(&self.arena, t)?,
            self.exprs.view(&self.arena, s)?,
        ) {
            (ExprView::Lam { ty, body, .. }, _) => {
                return self.push_defeq_and_run(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    DE_LAM_ETA_INFER,
                    delta_steps,
                    saved_scratch,
                    ty,
                    body,
                    s,
                    0,
                    0,
                    VmTask::Infer(s),
                    vm_depth,
                );
            }
            (_, ExprView::Lam { ty, body, .. }) => {
                return self.push_defeq_and_run(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    DE_LAM_ETA_INFER,
                    delta_steps,
                    saved_scratch,
                    ty,
                    body,
                    t,
                    0,
                    0,
                    VmTask::Infer(t),
                    vm_depth,
                );
            }
            _ => {}
        }

        // Const vs Const
        if self.same_const_head(t, s)? {
            return self.finish_defeq(a_orig, b_orig, saved_scratch, true);
        }

        // FVar vs FVar
        if let (ExprView::FVar(f1), ExprView::FVar(f2)) = (
            self.exprs.view(&self.arena, t)?,
            self.exprs.view(&self.arena, s)?,
        ) {
            return self.finish_defeq(a_orig, b_orig, saved_scratch, f1 == f2);
        }

        // Proj vs Proj
        if let (
            ExprView::Proj {
                sname: sn1,
                idx: i1,
                s: e1,
            },
            ExprView::Proj {
                sname: sn2,
                idx: i2,
                s: e2,
            },
        ) = (
            self.exprs.view(&self.arena, t)?,
            self.exprs.view(&self.arena, s)?,
        ) {
            if sn1 == sn2 && i1 == i2 {
                return self.push_defeq_and_run(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    DE_PROJ_EQ,
                    delta_steps,
                    saved_scratch,
                    0,
                    0,
                    0,
                    0,
                    0,
                    VmTask::DefEq { a: e1, b: e2 },
                    vm_depth,
                );
            }
        }

        self.defeq_structural_after_proj(a_orig, b_orig, t, s, delta_steps, saved_scratch, vm_depth)
    }

    #[allow(clippy::too_many_arguments)]
    fn defeq_structural_after_proj(
        &mut self,
        a_orig: u32,
        b_orig: u32,
        t: u32,
        s: u32,
        delta_steps: u32,
        saved_scratch: u32,
        vm_depth: &mut u32,
    ) -> Result<DispatchOut, ErrorKind> {
        self.arena.reset(saved_scratch);
        let (ht, at_off, at_len) = expr_ops::collect_app_spine(&mut self.arena, &self.exprs, t)?;
        let (hs, as_off, as_len) = expr_ops::collect_app_spine(&mut self.arena, &self.exprs, s)?;
        if (at_len > 0 || as_len > 0) && at_len == as_len {
            return self.push_defeq_and_run(
                a_orig,
                b_orig,
                t,
                s,
                DE_APP_HEAD,
                delta_steps,
                saved_scratch,
                at_off,
                as_off,
                at_len,
                0,
                0,
                VmTask::DefEq { a: ht, b: hs },
                vm_depth,
            );
        }
        self.arena.reset(saved_scratch);
        self.defeq_try_struct_eta(a_orig, b_orig, t, s, delta_steps, saved_scratch, false, vm_depth)
    }

    #[allow(clippy::too_many_arguments)]
    #[cold]
    #[inline(never)]
    fn defeq_try_struct_eta(
        &mut self,
        a_orig: u32,
        b_orig: u32,
        t: u32,
        s: u32,
        delta_steps: u32,
        saved_scratch: u32,
        side1: bool,
        vm_depth: &mut u32,
    ) -> Result<DispatchOut, ErrorKind> {
        let mut cur_side1 = side1;
        loop {
            self.arena.reset(saved_scratch);
            let (ctor_app, _other) = if !cur_side1 { (t, s) } else { (s, t) };
            let (head, args_off, args_len) =
                expr_ops::collect_app_spine(&mut self.arena, &self.exprs, ctor_app)?;
            let matched = (|| -> Result<Option<(u32, u32, u32)>, ErrorKind> {
                let ExprView::Const { name, .. } = self.exprs.view(&self.arena, head)? else {
                    return Ok(None);
                };
                let Some(c_entry) = self.env.lookup(&self.arena, name)? else {
                    return Ok(None);
                };
                if self.env.read_header(&self.arena, c_entry)?.kind != CONST_CTOR {
                    return Ok(None);
                }
                let c = self.env.read_ctor(&self.arena, c_entry)?;
                let Some(ind_entry) = self.env.lookup(&self.arena, c.ind_name)? else {
                    return Ok(None);
                };
                if self.env.read_header(&self.arena, ind_entry)?.kind != CONST_INDUCT {
                    return Ok(None);
                }
                let ind = self.env.read_induct(&self.arena, ind_entry)?;
                if ind.is_rec
                    || ind.is_prop
                    || ind.all_names_len != 1
                    || ind.ctors_len != 1
                    || ind.num_indices != 0
                {
                    return Ok(None);
                }
                if args_len != c.num_params + c.num_fields {
                    return Ok(None);
                }
                Ok(Some((c.num_params, c.num_fields, ind.name)))
            })()?;

            if let Some((num_params, num_fields, ind_name)) = matched {
                let sf = DE_SETA_INFER_C | if cur_side1 { DE_FLAG_SETA_SIDE1 } else { 0 };
                return self.push_defeq_and_run(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    sf,
                    delta_steps,
                    saved_scratch,
                    args_off,
                    num_params,
                    num_fields,
                    ind_name,
                    0,
                    VmTask::Infer(ctor_app),
                    vm_depth,
                );
            }
            if !cur_side1 {
                cur_side1 = true;
            } else {
                return self.finish_defeq(a_orig, b_orig, saved_scratch, false);
            }
        }
    }

    // -----------------------------------------------------------------------
    // Resume top frame on `FlatStack` when a child task delivers `val`
    // -----------------------------------------------------------------------

    fn resume_top_frame(
        &mut self,
        val: VmVal,
        vm_depth: &mut u32,
    ) -> Result<DispatchOut, ErrorKind> {
        let tag = self.stack.pop(&self.arena)?;
        *vm_depth = vm_depth.saturating_sub(1);

        match tag {
            F_INFER_APP => {
                let f = self.stack.pop_arr::<5>(&self.arena)?;
                let [e, arg_id, dom, body, stage] = f;
                let VmVal::Word(w) = val else {
                    return Err(ErrorKind::Other);
                };
                match stage {
                    0 => {
                        if let ExprView::Forall {
                            ty: fdom,
                            body: fbody,
                            ..
                        } = self.exprs.view(&self.arena, w)?
                        {
                            if let Some(arg_ty) = self.try_infer_fast(arg_id)? {
                                if arg_ty == fdom {
                                    let res = expr_ops::instantiate1(
                                        &mut self.arena,
                                        &mut self.exprs,
                                        &mut self.stack,
                                        &mut self.dag_scratch,
                                        fbody,
                                        arg_id,
                                    )?;
                                    self.store_infer_cache(e, res)?;
                                    return Ok(DispatchOut::Return(VmVal::Word(res)));
                                }
                                *vm_depth += 1;
                                self.stack.push_arr(
                                    &mut self.arena,
                                    &[e, arg_id, fdom, fbody, 3, F_INFER_APP],
                                )?;
                                return Ok(DispatchOut::PushAndRun(VmTask::DefEq {
                                    a: arg_ty,
                                    b: fdom,
                                }));
                            }
                            *vm_depth += 1;
                            self.stack.push_arr(
                                &mut self.arena,
                                &[e, arg_id, fdom, fbody, 2, F_INFER_APP],
                            )?;
                            return Ok(DispatchOut::PushAndRun(VmTask::Infer(arg_id)));
                        }
                        *vm_depth += 1;
                        self.stack
                            .push_arr(&mut self.arena, &[e, arg_id, 0, 0, 1, F_INFER_APP])?;
                        Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                            e: w,
                            unfold_delta: true,
                        }))
                    }
                    1 => {
                        let ExprView::Forall {
                            ty: fdom,
                            body: fbody,
                            ..
                        } = self.exprs.view(&self.arena, w)?
                        else {
                            return Err(ErrorKind::FunExpected);
                        };
                        if let Some(arg_ty) = self.try_infer_fast(arg_id)? {
                            if arg_ty == fdom {
                                let res = expr_ops::instantiate1(
                                    &mut self.arena,
                                    &mut self.exprs,
                                    &mut self.stack,
                                    &mut self.dag_scratch,
                                    fbody,
                                    arg_id,
                                )?;
                                self.store_infer_cache(e, res)?;
                                return Ok(DispatchOut::Return(VmVal::Word(res)));
                            }
                            *vm_depth += 1;
                            self.stack.push_arr(
                                &mut self.arena,
                                &[e, arg_id, fdom, fbody, 3, F_INFER_APP],
                            )?;
                            return Ok(DispatchOut::PushAndRun(VmTask::DefEq {
                                a: arg_ty,
                                b: fdom,
                            }));
                        }
                        *vm_depth += 1;
                        self.stack.push_arr(
                            &mut self.arena,
                            &[e, arg_id, fdom, fbody, 2, F_INFER_APP],
                        )?;
                        Ok(DispatchOut::PushAndRun(VmTask::Infer(arg_id)))
                    }
                    2 => {
                        if w == dom {
                            let res = expr_ops::instantiate1(
                                &mut self.arena,
                                &mut self.exprs,
                                &mut self.stack,
                                &mut self.dag_scratch,
                                body,
                                arg_id,
                            )?;
                            self.store_infer_cache(e, res)?;
                            return Ok(DispatchOut::Return(VmVal::Word(res)));
                        }
                        *vm_depth += 1;
                        self.stack.push_arr(
                            &mut self.arena,
                            &[e, arg_id, dom, body, 3, F_INFER_APP],
                        )?;
                        Ok(DispatchOut::PushAndRun(VmTask::DefEq { a: w, b: dom }))
                    }
                    3 => {
                        if w == 0 {
                            return Err(ErrorKind::AppTypeMismatch);
                        }
                        let res = expr_ops::instantiate1(
                            &mut self.arena,
                            &mut self.exprs,
                            &mut self.stack,
                            &mut self.dag_scratch,
                            body,
                            arg_id,
                        )?;
                        self.store_infer_cache(e, res)?;
                        Ok(DispatchOut::Return(VmVal::Word(res)))
                    }
                    _ => Err(ErrorKind::StackOverflow),
                }
            }

            F_INFER_LAM => {
                let f = self.stack.pop_arr::<7>(&self.arena)?;
                let [e, name, bi, ty, body, fid, sl] = f;
                let VmVal::Word(w) = val else {
                    return Err(ErrorKind::Other);
                };
                match sl & 3 {
                    0 => {
                        if matches!(self.exprs.view(&self.arena, w)?, ExprView::Sort(_)) {
                            let saved_lctx = self.lctx.len();
                            let (nfid, fexpr) = self.lctx_fvar()?;
                            self.lctx.push(&mut self.arena, nfid, ty, SENTINEL)?;
                            let body_inst = expr_ops::instantiate1(
                                &mut self.arena,
                                &mut self.exprs,
                                &mut self.stack,
                                &mut self.dag_scratch,
                                body,
                                fexpr,
                            )?;
                            *vm_depth += 1;
                            self.stack.push_arr(
                                &mut self.arena,
                                &[e, name, bi, ty, body, nfid, (saved_lctx << 2) | 2, F_INFER_LAM],
                            )?;
                            return Ok(DispatchOut::PushAndRun(VmTask::Infer(body_inst)));
                        }
                        *vm_depth += 1;
                        self.stack.push_arr(
                            &mut self.arena,
                            &[e, name, bi, ty, body, 0, 1, F_INFER_LAM],
                        )?;
                        Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                            e: w,
                            unfold_delta: true,
                        }))
                    }
                    1 => {
                        if !matches!(self.exprs.view(&self.arena, w)?, ExprView::Sort(_)) {
                            return Err(ErrorKind::TypeExpected);
                        }
                        let saved_lctx = self.lctx.len();
                        let (nfid, fexpr) = self.lctx_fvar()?;
                        self.lctx.push(&mut self.arena, nfid, ty, SENTINEL)?;
                        let body_inst = expr_ops::instantiate1(
                            &mut self.arena,
                            &mut self.exprs,
                            &mut self.stack,
                            &mut self.dag_scratch,
                            body,
                            fexpr,
                        )?;
                        *vm_depth += 1;
                        self.stack.push_arr(
                            &mut self.arena,
                            &[e, name, bi, ty, body, nfid, (saved_lctx << 2) | 2, F_INFER_LAM],
                        )?;
                        Ok(DispatchOut::PushAndRun(VmTask::Infer(body_inst)))
                    }
                    2 => {
                        self.lctx.pop_to(&mut self.arena, sl >> 2)?;
                        let abs = expr_ops::abstract_fvar1(
                            &mut self.arena,
                            &mut self.exprs,
                            &mut self.stack,
                            &mut self.dag_scratch,
                            w,
                            fid,
                        )?;
                        let res = self.exprs.mk_forall(&mut self.arena, name, bi, ty, abs)?;
                        self.store_infer_cache(e, res)?;
                        Ok(DispatchOut::Return(VmVal::Word(res)))
                    }
                    _ => Err(ErrorKind::StackOverflow),
                }
            }

            F_INFER_FORALL => {
                let f = self.stack.pop_arr::<6>(&self.arena)?;
                let [e, ty, body, fid, l1, sl] = f;
                let VmVal::Word(w) = val else {
                    return Err(ErrorKind::Other);
                };
                match sl & 3 {
                    0 => {
                        if let ExprView::Sort(l1_raw) = self.exprs.view(&self.arena, w)? {
                            let nl1 = level::normalize(
                                &mut self.arena,
                                &mut self.levels,
                                &mut self.stack,
                                l1_raw,
                            )?;
                            let saved_lctx = self.lctx.len();
                            let (nfid, fexpr) = self.lctx_fvar()?;
                            self.lctx.push(&mut self.arena, nfid, ty, SENTINEL)?;
                            let body_inst = expr_ops::instantiate1(
                                &mut self.arena,
                                &mut self.exprs,
                                &mut self.stack,
                                &mut self.dag_scratch,
                                body,
                                fexpr,
                            )?;
                            *vm_depth += 1;
                            self.stack.push_arr(
                                &mut self.arena,
                                &[e, ty, body, nfid, nl1, (saved_lctx << 2) | 2, F_INFER_FORALL],
                            )?;
                            return Ok(DispatchOut::PushAndRun(VmTask::Infer(body_inst)));
                        }
                        *vm_depth += 1;
                        self.stack
                            .push_arr(&mut self.arena, &[e, ty, body, 0, 0, 1, F_INFER_FORALL])?;
                        Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                            e: w,
                            unfold_delta: true,
                        }))
                    }
                    1 => {
                        let ExprView::Sort(l1_raw) = self.exprs.view(&self.arena, w)? else {
                            return Err(ErrorKind::TypeExpected);
                        };
                        let nl1 = level::normalize(
                            &mut self.arena,
                            &mut self.levels,
                            &mut self.stack,
                            l1_raw,
                        )?;
                        let saved_lctx = self.lctx.len();
                        let (nfid, fexpr) = self.lctx_fvar()?;
                        self.lctx.push(&mut self.arena, nfid, ty, SENTINEL)?;
                        let body_inst = expr_ops::instantiate1(
                            &mut self.arena,
                            &mut self.exprs,
                            &mut self.stack,
                            &mut self.dag_scratch,
                            body,
                            fexpr,
                        )?;
                        *vm_depth += 1;
                        self.stack.push_arr(
                            &mut self.arena,
                            &[e, ty, body, nfid, nl1, (saved_lctx << 2) | 2, F_INFER_FORALL],
                        )?;
                        Ok(DispatchOut::PushAndRun(VmTask::Infer(body_inst)))
                    }
                    2 => {
                        if let ExprView::Sort(l2_raw) = self.exprs.view(&self.arena, w)? {
                            self.lctx.pop_to(&mut self.arena, sl >> 2)?;
                            let nl2 = level::normalize(
                                &mut self.arena,
                                &mut self.levels,
                                &mut self.stack,
                                l2_raw,
                            )?;
                            let im = level::mk_norm_imax_inner(
                                &mut self.arena,
                                &mut self.levels,
                                l1,
                                nl2,
                            )?;
                            let res = self.exprs.mk_sort(&mut self.arena, &self.levels, im)?;
                            self.store_infer_cache(e, res)?;
                            return Ok(DispatchOut::Return(VmVal::Word(res)));
                        }
                        let saved_lctx = sl >> 2;
                        *vm_depth += 1;
                        self.stack.push_arr(
                            &mut self.arena,
                            &[e, ty, body, fid, l1, (saved_lctx << 2) | 3, F_INFER_FORALL],
                        )?;
                        Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                            e: w,
                            unfold_delta: true,
                        }))
                    }
                    3 => {
                        self.lctx.pop_to(&mut self.arena, sl >> 2)?;
                        let ExprView::Sort(l2_raw) = self.exprs.view(&self.arena, w)? else {
                            return Err(ErrorKind::TypeExpected);
                        };
                        let nl2 = level::normalize(
                            &mut self.arena,
                            &mut self.levels,
                            &mut self.stack,
                            l2_raw,
                        )?;
                        let im = level::mk_norm_imax_inner(
                            &mut self.arena,
                            &mut self.levels,
                            l1,
                            nl2,
                        )?;
                        let res = self.exprs.mk_sort(&mut self.arena, &self.levels, im)?;
                        self.store_infer_cache(e, res)?;
                        Ok(DispatchOut::Return(VmVal::Word(res)))
                    }
                    _ => Err(ErrorKind::StackOverflow),
                }
            }

            F_INFER_LET => {
                let f = self.stack.pop_arr::<6>(&self.arena)?;
                let [e, ty, val_e, body, fid, sl] = f;
                let VmVal::Word(w) = val else {
                    return Err(ErrorKind::Other);
                };
                match sl & 7 {
                    0 => {
                        if matches!(self.exprs.view(&self.arena, w)?, ExprView::Sort(_)) {
                            *vm_depth += 1;
                            self.stack.push_arr(
                                &mut self.arena,
                                &[e, ty, val_e, body, 0, 2, F_INFER_LET],
                            )?;
                            return Ok(DispatchOut::PushAndRun(VmTask::Infer(val_e)));
                        }
                        *vm_depth += 1;
                        self.stack
                            .push_arr(&mut self.arena, &[e, ty, val_e, body, 0, 1, F_INFER_LET])?;
                        Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                            e: w,
                            unfold_delta: true,
                        }))
                    }
                    1 => {
                        if !matches!(self.exprs.view(&self.arena, w)?, ExprView::Sort(_)) {
                            return Err(ErrorKind::TypeExpected);
                        }
                        *vm_depth += 1;
                        self.stack
                            .push_arr(&mut self.arena, &[e, ty, val_e, body, 0, 2, F_INFER_LET])?;
                        Ok(DispatchOut::PushAndRun(VmTask::Infer(val_e)))
                    }
                    2 => {
                        *vm_depth += 1;
                        self.stack
                            .push_arr(&mut self.arena, &[e, ty, val_e, body, 0, 3, F_INFER_LET])?;
                        Ok(DispatchOut::PushAndRun(VmTask::DefEq { a: w, b: ty }))
                    }
                    3 => {
                        if w == 0 {
                            return Err(ErrorKind::LetTypeMismatch);
                        }
                        let saved_lctx = self.lctx.len();
                        let (nfid, fexpr) = self.lctx_fvar()?;
                        self.lctx.push(&mut self.arena, nfid, ty, val_e)?;
                        let body_inst = expr_ops::instantiate1(
                            &mut self.arena,
                            &mut self.exprs,
                            &mut self.stack,
                            &mut self.dag_scratch,
                            body,
                            fexpr,
                        )?;
                        *vm_depth += 1;
                        self.stack.push_arr(
                            &mut self.arena,
                            &[e, ty, val_e, body, nfid, (saved_lctx << 3) | 4, F_INFER_LET],
                        )?;
                        Ok(DispatchOut::PushAndRun(VmTask::Infer(body_inst)))
                    }
                    4 => {
                        self.lctx.pop_to(&mut self.arena, sl >> 3)?;
                        let abs = expr_ops::abstract_fvar1(
                            &mut self.arena,
                            &mut self.exprs,
                            &mut self.stack,
                            &mut self.dag_scratch,
                            w,
                            fid,
                        )?;
                        let res = if abs != w {
                            expr_ops::instantiate1(
                                &mut self.arena,
                                &mut self.exprs,
                                &mut self.stack,
                                &mut self.dag_scratch,
                                abs,
                                val_e,
                            )?
                        } else {
                            w
                        };
                        self.store_infer_cache(e, res)?;
                        Ok(DispatchOut::Return(VmVal::Word(res)))
                    }
                    _ => Err(ErrorKind::StackOverflow),
                }
            }

            F_INFER_PROJ => {
                let f = self.stack.pop_arr::<11>(&self.arena)?;
                let [e, sname, idx, s, ind_entry, ctor_entry, params_off, params_len, cur_or_fty, step_st, saved_scratch] =
                    f;
                let VmVal::Word(w) = val else {
                    self.arena.reset(saved_scratch);
                    return Err(ErrorKind::Other);
                };
                let stage = step_st & 0xf;
                let step = step_st >> 4;
                match stage {
                    0 => {
                        *vm_depth += 1;
                        self.stack.push_arr(
                            &mut self.arena,
                            &[
                                e,
                                sname,
                                idx,
                                s,
                                ind_entry,
                                ctor_entry,
                                0,
                                0,
                                0,
                                1,
                                saved_scratch,
                                F_INFER_PROJ,
                            ],
                        )?;
                        Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                            e: w,
                            unfold_delta: true,
                        }))
                    }
                    1 => {
                        let ind = self.env.read_induct(&self.arena, ind_entry)?;
                        let ctor = self.env.read_ctor(&self.arena, ctor_entry)?;
                        let (head, p_off, p_len) =
                            expr_ops::collect_app_spine(&mut self.arena, &self.exprs, w)?;
                        let ExprView::Const {
                            name,
                            ls_off,
                            ls_len,
                        } = self.exprs.view(&self.arena, head)?
                        else {
                            self.arena.reset(saved_scratch);
                            return Err(ErrorKind::InvalidProj);
                        };
                        if name != sname || p_len != ind.num_params {
                            self.arena.reset(saved_scratch);
                            return Err(ErrorKind::InvalidProj);
                        }
                        let cur_ty = expr_ops::subst_expr_levels(
                            &mut self.arena,
                            &mut self.levels,
                            &mut self.exprs,
                            &mut self.stack,
                &mut self.dag_scratch,
                            ctor.ty,
                            ctor.lparams_off,
                            ctor.lparams_len,
                            ls_off,
                            ls_len,
                        )?;
                        *vm_depth += 1;
                        self.stack.push_arr(
                            &mut self.arena,
                            &[
                                e,
                                sname,
                                idx,
                                s,
                                ind_entry,
                                ctor_entry,
                                p_off,
                                p_len,
                                cur_ty,
                                2,
                                saved_scratch,
                                F_INFER_PROJ,
                            ],
                        )?;
                        Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                            e: cur_ty,
                            unfold_delta: true,
                        }))
                    }
                    2 => {
                        let total_peels = params_len + idx;
                        if step < total_peels {
                            let ExprView::Forall { body, .. } = self.exprs.view(&self.arena, w)?
                            else {
                                self.arena.reset(saved_scratch);
                                return Err(ErrorKind::InvalidProj);
                            };
                            let next_ty = if self.exprs.lbr(&self.arena, body)? == 0 {
                                body
                            } else {
                                let arg = if step < params_len {
                                    self.arena.get(params_off + step)?
                                } else {
                                    self.exprs
                                        .mk_proj(&mut self.arena, sname, step - params_len, s)?
                                };
                                expr_ops::instantiate1(
                                    &mut self.arena,
                                    &mut self.exprs,
                                    &mut self.stack,
                                    &mut self.dag_scratch,
                                    body,
                                    arg,
                                )?
                            };
                            *vm_depth += 1;
                            self.stack.push_arr(
                                &mut self.arena,
                                &[
                                    e,
                                    sname,
                                    idx,
                                    s,
                                    ind_entry,
                                    ctor_entry,
                                    params_off,
                                    params_len,
                                    next_ty,
                                    ((step + 1) << 4) | 2,
                                    saved_scratch,
                                    F_INFER_PROJ,
                                ],
                            )?;
                            Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                                e: next_ty,
                                unfold_delta: true,
                            }))
                        } else {
                            let ExprView::Forall { ty: field_ty, .. } =
                                self.exprs.view(&self.arena, w)?
                            else {
                                self.arena.reset(saved_scratch);
                                return Err(ErrorKind::InvalidProj);
                            };
                            let ind = self.env.read_induct(&self.arena, ind_entry)?;
                            if ind.is_prop {
                                *vm_depth += 1;
                                self.stack.push_arr(
                                    &mut self.arena,
                                    &[
                                        e,
                                        sname,
                                        idx,
                                        s,
                                        ind_entry,
                                        ctor_entry,
                                        params_off,
                                        params_len,
                                        field_ty,
                                        3,
                                        saved_scratch,
                                        F_INFER_PROJ,
                                    ],
                                )?;
                                Ok(DispatchOut::PushAndRun(VmTask::Infer(field_ty)))
                            } else {
                                self.arena.reset(saved_scratch);
                                self.store_infer_cache(e, field_ty)?;
                                Ok(DispatchOut::Return(VmVal::Word(field_ty)))
                            }
                        }
                    }
                    3 => {
                        *vm_depth += 1;
                        self.stack.push_arr(
                            &mut self.arena,
                            &[
                                e,
                                sname,
                                idx,
                                s,
                                ind_entry,
                                ctor_entry,
                                params_off,
                                params_len,
                                cur_or_fty,
                                4,
                                saved_scratch,
                                F_INFER_PROJ,
                            ],
                        )?;
                        Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                            e: w,
                            unfold_delta: true,
                        }))
                    }
                    4 => {
                        self.arena.reset(saved_scratch);
                        let is_p = match self.exprs.view(&self.arena, w)? {
                            ExprView::Sort(l) => {
                                let nl = level::normalize(
                                    &mut self.arena,
                                    &mut self.levels,
                                    &mut self.stack,
                                    l,
                                )?;
                                self.levels.is_zero(&self.arena, nl)?
                            }
                            _ => false,
                        };
                        if !is_p {
                            return Err(ErrorKind::InvalidProj);
                        }
                        self.store_infer_cache(e, cur_or_fty)?;
                        Ok(DispatchOut::Return(VmVal::Word(cur_or_fty)))
                    }
                    _ => {
                        self.arena.reset(saved_scratch);
                        Err(ErrorKind::StackOverflow)
                    }
                }
            }

            F_WHNF => self.resume_whnf(val, vm_depth),

            F_EVAL_NAT => {
                let f = self.stack.pop_arr::<2>(&self.arena)?;
                let [succ_count, steps] = f;
                let VmVal::Word(w) = val else {
                    return Err(ErrorKind::Other);
                };
                match self.exprs.view(&self.arena, w)? {
                    ExprView::LitNat(sidx) => {
                        Ok(DispatchOut::Return(VmVal::NatLit(sidx, succ_count)))
                    }
                    ExprView::Const { name, .. } if name == self.nm_nat_zero => {
                        Ok(DispatchOut::Return(VmVal::NatLit(NAT_ZERO, succ_count)))
                    }
                    ExprView::App { fn_id, arg_id } => {
                        if matches!(self.exprs.view(&self.arena, fn_id)?, ExprView::Const { name, .. } if name == self.nm_nat_succ)
                        {
                            let ns = steps + 1;
                            if ns > MAX_WHNF_STEPS {
                                return Err(ErrorKind::WhnfLimit);
                            }
                            let nsc = succ_count
                                .checked_add(1)
                                .ok_or(ErrorKind::WhnfLimit)?;
                            *vm_depth += 1;
                            self.stack
                                .push_arr(&mut self.arena, &[nsc, ns, F_EVAL_NAT])?;
                            return Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                                e: arg_id,
                                unfold_delta: true,
                            }));
                        }
                        Ok(DispatchOut::Return(VmVal::NatLit(NAT_NONE, 0)))
                    }
                    _ => Ok(DispatchOut::Return(VmVal::NatLit(NAT_NONE, 0))),
                }
            }

            F_DEFEQ => self.resume_defeq(val, vm_depth),

            F_INFER_APP_SPINE => {
                let f = self.stack.pop_arr::<9>(&self.arena)?;
                let [e, args_off, args_len, cur_ty, arg_idx, subst_start, dom, stage, saved_scratch] =
                    f;
                let VmVal::Word(w) = val else {
                    self.arena.reset(saved_scratch);
                    return Err(ErrorKind::Other);
                };
                match stage {
                    0 => self.infer_app_spine_step(
                        e,
                        args_off,
                        args_len,
                        w,
                        0,
                        0,
                        saved_scratch,
                        vm_depth,
                    ),
                    1 => {
                        let ExprView::Forall {
                            ty: fdom,
                            body: fbody,
                            ..
                        } = self.exprs.view(&self.arena, w)?
                        else {
                            self.arena.reset(saved_scratch);
                            return Err(ErrorKind::FunExpected);
                        };
                        let arg_e = self.arena.get(args_off + arg_idx)?;
                        if let Some(arg_ty) = self.try_infer_fast(arg_e)? {
                            if arg_ty == fdom {
                                return self.infer_app_spine_step(
                                    e,
                                    args_off,
                                    args_len,
                                    fbody,
                                    arg_idx + 1,
                                    subst_start,
                                    saved_scratch,
                                    vm_depth,
                                );
                            }
                            *vm_depth += 1;
                            self.stack.push_arr(
                                &mut self.arena,
                                &[
                                    e,
                                    args_off,
                                    args_len,
                                    fbody,
                                    arg_idx,
                                    subst_start,
                                    fdom,
                                    3,
                                    saved_scratch,
                                    F_INFER_APP_SPINE,
                                ],
                            )?;
                            return Ok(DispatchOut::PushAndRun(VmTask::DefEq {
                                a: arg_ty,
                                b: fdom,
                            }));
                        }
                        *vm_depth += 1;
                        self.stack.push_arr(
                            &mut self.arena,
                            &[
                                e,
                                args_off,
                                args_len,
                                fbody,
                                arg_idx,
                                subst_start,
                                fdom,
                                2,
                                saved_scratch,
                                F_INFER_APP_SPINE,
                            ],
                        )?;
                        Ok(DispatchOut::PushAndRun(VmTask::Infer(arg_e)))
                    }
                    2 => {
                        if w == dom {
                            return self.infer_app_spine_step(
                                e,
                                args_off,
                                args_len,
                                cur_ty,
                                arg_idx + 1,
                                subst_start,
                                saved_scratch,
                                vm_depth,
                            );
                        }
                        *vm_depth += 1;
                        self.stack.push_arr(
                            &mut self.arena,
                            &[
                                e,
                                args_off,
                                args_len,
                                cur_ty,
                                arg_idx,
                                subst_start,
                                dom,
                                3,
                                saved_scratch,
                                F_INFER_APP_SPINE,
                            ],
                        )?;
                        Ok(DispatchOut::PushAndRun(VmTask::DefEq { a: w, b: dom }))
                    }
                    3 => {
                        if w == 0 {
                            self.arena.reset(saved_scratch);
                            return Err(ErrorKind::AppTypeMismatch);
                        }
                        self.infer_app_spine_step(
                            e,
                            args_off,
                            args_len,
                            cur_ty,
                            arg_idx + 1,
                            subst_start,
                            saved_scratch,
                            vm_depth,
                        )
                    }
                    _ => {
                        self.arena.reset(saved_scratch);
                        Err(ErrorKind::StackOverflow)
                    }
                }
            }

            F_INFER_LAM_TEL => {
                let f = self.stack.pop_arr::<9>(&self.arena)?;
                let [e, orig_tys_off, count, idx, inner_body, fids_off, fexprs_off, sl, saved_scratch] =
                    f;
                let saved_lctx = sl >> 2;
                let stage = sl & 3;
                let VmVal::Word(w) = val else {
                    self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                    self.arena.reset(saved_scratch);
                    return Err(ErrorKind::Other);
                };
                match stage {
                    0 => {
                        if matches!(self.exprs.view(&self.arena, w)?, ExprView::Sort(_)) {
                            let inst_ty = self.arena.get(fids_off + idx)?;
                            let (fid, fexpr) = self.lctx_fvar()?;
                            self.lctx.push(&mut self.arena, fid, inst_ty, SENTINEL)?;
                            self.arena.set(fids_off + idx, fid)?;
                            self.arena.set(fexprs_off + idx, fexpr)?;
                            return self.infer_lam_tel_advance(
                                e,
                                orig_tys_off,
                                count,
                                idx + 1,
                                inner_body,
                                fids_off,
                                fexprs_off,
                                saved_lctx,
                                saved_scratch,
                                vm_depth,
                            );
                        }
                        *vm_depth += 1;
                        self.stack.push_arr(
                            &mut self.arena,
                            &[
                                e,
                                orig_tys_off,
                                count,
                                idx,
                                inner_body,
                                fids_off,
                                fexprs_off,
                                (saved_lctx << 2) | 1,
                                saved_scratch,
                                F_INFER_LAM_TEL,
                            ],
                        )?;
                        Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                            e: w,
                            unfold_delta: true,
                        }))
                    }
                    1 => {
                        if !matches!(self.exprs.view(&self.arena, w)?, ExprView::Sort(_)) {
                            self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                            self.arena.reset(saved_scratch);
                            return Err(ErrorKind::TypeExpected);
                        }
                        let inst_ty = self.arena.get(fids_off + idx)?;
                        let (fid, fexpr) = self.lctx_fvar()?;
                        self.lctx.push(&mut self.arena, fid, inst_ty, SENTINEL)?;
                        self.arena.set(fids_off + idx, fid)?;
                        self.arena.set(fexprs_off + idx, fexpr)?;
                        self.infer_lam_tel_advance(
                            e,
                            orig_tys_off,
                            count,
                            idx + 1,
                            inner_body,
                            fids_off,
                            fexprs_off,
                            saved_lctx,
                            saved_scratch,
                            vm_depth,
                        )
                    }
                    2 => self.finish_lam_tel(
                        e,
                        orig_tys_off,
                        fids_off,
                        count,
                        saved_lctx,
                        saved_scratch,
                        w,
                    ),
                    _ => {
                        self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                        self.arena.reset(saved_scratch);
                        Err(ErrorKind::StackOverflow)
                    }
                }
            }

            F_INFER_FORALL_TEL => {
                let f = self.stack.pop_arr::<9>(&self.arena)?;
                let [e, tys_off, count, idx, inner_body, lvls_off, fexprs_off, sl, saved_scratch] =
                    f;
                let saved_lctx = sl >> 2;
                let stage = sl & 3;
                let VmVal::Word(w) = val else {
                    self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                    self.arena.reset(saved_scratch);
                    return Err(ErrorKind::Other);
                };
                match stage {
                    0 => {
                        if let ExprView::Sort(l_raw) = self.exprs.view(&self.arena, w)? {
                            let inst_ty = self.arena.get(lvls_off + idx)?;
                            let nl = level::normalize(
                                &mut self.arena,
                                &mut self.levels,
                                &mut self.stack,
                                l_raw,
                            )?;
                            self.arena.set(lvls_off + idx, nl)?;
                            let (fid, fexpr) = self.lctx_fvar()?;
                            self.lctx.push(&mut self.arena, fid, inst_ty, SENTINEL)?;
                            self.arena.set(fexprs_off + idx, fexpr)?;
                            return self.infer_forall_tel_advance(
                                e,
                                tys_off,
                                count,
                                idx + 1,
                                inner_body,
                                lvls_off,
                                fexprs_off,
                                saved_lctx,
                                saved_scratch,
                                vm_depth,
                            );
                        }
                        *vm_depth += 1;
                        self.stack.push_arr(
                            &mut self.arena,
                            &[
                                e,
                                tys_off,
                                count,
                                idx,
                                inner_body,
                                lvls_off,
                                fexprs_off,
                                (saved_lctx << 2) | 1,
                                saved_scratch,
                                F_INFER_FORALL_TEL,
                            ],
                        )?;
                        Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                            e: w,
                            unfold_delta: true,
                        }))
                    }
                    1 => {
                        let ExprView::Sort(l_raw) = self.exprs.view(&self.arena, w)? else {
                            self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                            self.arena.reset(saved_scratch);
                            return Err(ErrorKind::TypeExpected);
                        };
                        let inst_ty = self.arena.get(lvls_off + idx)?;
                        let nl = level::normalize(
                            &mut self.arena,
                            &mut self.levels,
                            &mut self.stack,
                            l_raw,
                        )?;
                        self.arena.set(lvls_off + idx, nl)?;
                        let (fid, fexpr) = self.lctx_fvar()?;
                        self.lctx.push(&mut self.arena, fid, inst_ty, SENTINEL)?;
                        self.arena.set(fexprs_off + idx, fexpr)?;
                        self.infer_forall_tel_advance(
                            e,
                            tys_off,
                            count,
                            idx + 1,
                            inner_body,
                            lvls_off,
                            fexprs_off,
                            saved_lctx,
                            saved_scratch,
                            vm_depth,
                        )
                    }
                    2 => {
                        if let ExprView::Sort(lb_raw) = self.exprs.view(&self.arena, w)? {
                            self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                            let mut acc = level::normalize(
                                &mut self.arena,
                                &mut self.levels,
                                &mut self.stack,
                                lb_raw,
                            )?;
                            let mut k = count;
                            while k > 0 {
                                k -= 1;
                                let lk = self.arena.get(lvls_off + k)?;
                                acc = level::mk_norm_imax_inner(
                                    &mut self.arena,
                                    &mut self.levels,
                                    lk,
                                    acc,
                                )?;
                            }
                            let res = self.exprs.mk_sort(&mut self.arena, &self.levels, acc)?;
                            self.arena.reset(saved_scratch);
                            self.store_infer_cache(e, res)?;
                            return Ok(DispatchOut::Return(VmVal::Word(res)));
                        }
                        *vm_depth += 1;
                        self.stack.push_arr(
                            &mut self.arena,
                            &[
                                e,
                                tys_off,
                                count,
                                count,
                                inner_body,
                                lvls_off,
                                fexprs_off,
                                (saved_lctx << 2) | 3,
                                saved_scratch,
                                F_INFER_FORALL_TEL,
                            ],
                        )?;
                        Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                            e: w,
                            unfold_delta: true,
                        }))
                    }
                    3 => {
                        self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                        let ExprView::Sort(lb_raw) = self.exprs.view(&self.arena, w)? else {
                            self.arena.reset(saved_scratch);
                            return Err(ErrorKind::TypeExpected);
                        };
                        let mut acc = level::normalize(
                            &mut self.arena,
                            &mut self.levels,
                            &mut self.stack,
                            lb_raw,
                        )?;
                        let mut k = count;
                        while k > 0 {
                            k -= 1;
                            let lk = self.arena.get(lvls_off + k)?;
                            acc = level::mk_norm_imax_inner(
                                &mut self.arena,
                                &mut self.levels,
                                lk,
                                acc,
                            )?;
                        }
                        let res = self.exprs.mk_sort(&mut self.arena, &self.levels, acc)?;
                        self.arena.reset(saved_scratch);
                        self.store_infer_cache(e, res)?;
                        Ok(DispatchOut::Return(VmVal::Word(res)))
                    }
                    _ => {
                        self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                        self.arena.reset(saved_scratch);
                        Err(ErrorKind::StackOverflow)
                    }
                }
            }

            F_INFER_LET_TEL => {
                let f = self.stack.pop_arr::<9>(&self.arena)?;
                let [e, lets_off, count, idx, inner_body, fids_vals_off, fexprs_off, sl, saved_scratch] =
                    f;
                let saved_lctx = sl >> 3;
                let stage = sl & 7;
                let VmVal::Word(w) = val else {
                    self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                    self.arena.reset(saved_scratch);
                    return Err(ErrorKind::Other);
                };
                match stage {
                    0 => {
                        if matches!(self.exprs.view(&self.arena, w)?, ExprView::Sort(_)) {
                            let inst_val = self.arena.get(fids_vals_off + idx * 3 + 2)?;
                            *vm_depth += 1;
                            self.stack.push_arr(
                                &mut self.arena,
                                &[
                                    e,
                                    lets_off,
                                    count,
                                    idx,
                                    inner_body,
                                    fids_vals_off,
                                    fexprs_off,
                                    (saved_lctx << 3) | 2,
                                    saved_scratch,
                                    F_INFER_LET_TEL,
                                ],
                            )?;
                            return Ok(DispatchOut::PushAndRun(VmTask::Infer(inst_val)));
                        }
                        *vm_depth += 1;
                        self.stack.push_arr(
                            &mut self.arena,
                            &[
                                e,
                                lets_off,
                                count,
                                idx,
                                inner_body,
                                fids_vals_off,
                                fexprs_off,
                                (saved_lctx << 3) | 1,
                                saved_scratch,
                                F_INFER_LET_TEL,
                            ],
                        )?;
                        Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                            e: w,
                            unfold_delta: true,
                        }))
                    }
                    1 => {
                        if !matches!(self.exprs.view(&self.arena, w)?, ExprView::Sort(_)) {
                            self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                            self.arena.reset(saved_scratch);
                            return Err(ErrorKind::TypeExpected);
                        }
                        let inst_val = self.arena.get(fids_vals_off + idx * 3 + 2)?;
                        *vm_depth += 1;
                        self.stack.push_arr(
                            &mut self.arena,
                            &[
                                e,
                                lets_off,
                                count,
                                idx,
                                inner_body,
                                fids_vals_off,
                                fexprs_off,
                                (saved_lctx << 3) | 2,
                                saved_scratch,
                                F_INFER_LET_TEL,
                            ],
                        )?;
                        Ok(DispatchOut::PushAndRun(VmTask::Infer(inst_val)))
                    }
                    2 => {
                        let inst_ty = self.arena.get(fids_vals_off + idx * 3 + 1)?;
                        *vm_depth += 1;
                        self.stack.push_arr(
                            &mut self.arena,
                            &[
                                e,
                                lets_off,
                                count,
                                idx,
                                inner_body,
                                fids_vals_off,
                                fexprs_off,
                                (saved_lctx << 3) | 3,
                                saved_scratch,
                                F_INFER_LET_TEL,
                            ],
                        )?;
                        Ok(DispatchOut::PushAndRun(VmTask::DefEq { a: w, b: inst_ty }))
                    }
                    3 => {
                        if w == 0 {
                            self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                            self.arena.reset(saved_scratch);
                            return Err(ErrorKind::LetTypeMismatch);
                        }
                        let base = fids_vals_off + idx * 3;
                        let inst_ty = self.arena.get(base + 1)?;
                        let inst_val = self.arena.get(base + 2)?;
                        let (fid, fexpr) = self.lctx_fvar()?;
                        self.lctx.push(&mut self.arena, fid, inst_ty, inst_val)?;
                        self.arena.set(base, fid)?;
                        self.arena.set(fexprs_off + idx, fexpr)?;
                        let next_idx = idx + 1;
                        if next_idx < count {
                            let orig_ty = self.arena.get(lets_off + next_idx * 2)?;
                            let orig_val = self.arena.get(lets_off + next_idx * 2 + 1)?;
                            let next_ty = expr_ops::instantiate_many_rev(
                                &mut self.arena,
                                &mut self.exprs,
                                &mut self.stack,
                                &mut self.dag_scratch,
                                orig_ty,
                                fexprs_off,
                                next_idx,
                            )?;
                            let next_val = expr_ops::instantiate_many_rev(
                                &mut self.arena,
                                &mut self.exprs,
                                &mut self.stack,
                                &mut self.dag_scratch,
                                orig_val,
                                fexprs_off,
                                next_idx,
                            )?;
                            let nbase = fids_vals_off + next_idx * 3;
                            self.arena.set(nbase + 1, next_ty)?;
                            self.arena.set(nbase + 2, next_val)?;
                            *vm_depth += 1;
                            self.stack.push_arr(
                                &mut self.arena,
                                &[
                                    e,
                                    lets_off,
                                    count,
                                    next_idx,
                                    inner_body,
                                    fids_vals_off,
                                    fexprs_off,
                                    saved_lctx << 3,
                                    saved_scratch,
                                    F_INFER_LET_TEL,
                                ],
                            )?;
                            Ok(DispatchOut::PushAndRun(VmTask::Infer(next_ty)))
                        } else {
                            let body_inst = expr_ops::instantiate_many_rev(
                                &mut self.arena,
                                &mut self.exprs,
                                &mut self.stack,
                                &mut self.dag_scratch,
                                inner_body,
                                fexprs_off,
                                count,
                            )?;
                            *vm_depth += 1;
                            self.stack.push_arr(
                                &mut self.arena,
                                &[
                                    e,
                                    lets_off,
                                    count,
                                    count,
                                    inner_body,
                                    fids_vals_off,
                                    fexprs_off,
                                    (saved_lctx << 3) | 4,
                                    saved_scratch,
                                    F_INFER_LET_TEL,
                                ],
                            )?;
                            Ok(DispatchOut::PushAndRun(VmTask::Infer(body_inst)))
                        }
                    }
                    4 => {
                        self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                        let mut res = w;
                        let mut k = count;
                        while k > 0 && self.exprs.has_fvar(&self.arena, res)? {
                            k -= 1;
                            let base = fids_vals_off + k * 3;
                            let fid = self.arena.get(base)?;
                            let ival = self.arena.get(base + 2)?;
                            let abs = expr_ops::abstract_fvar1(
                                &mut self.arena,
                                &mut self.exprs,
                                &mut self.stack,
                &mut self.dag_scratch,
                                res,
                                fid,
                            )?;
                            if abs != res {
                                res = expr_ops::instantiate1(
                                    &mut self.arena,
                                    &mut self.exprs,
                                    &mut self.stack,
                &mut self.dag_scratch,
                                    abs,
                                    ival,
                                )?;
                            }
                        }
                        self.arena.reset(saved_scratch);
                        self.store_infer_cache(e, res)?;
                        Ok(DispatchOut::Return(VmVal::Word(res)))
                    }
                    _ => {
                        self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                        self.arena.reset(saved_scratch);
                        Err(ErrorKind::StackOverflow)
                    }
                }
            }

            _ => Err(ErrorKind::StackOverflow),
        }
    }

    fn resume_whnf(&mut self, val: VmVal, vm_depth: &mut u32) -> Result<DispatchOut, ErrorKind> {
        let f = self.stack.pop_arr::<11>(&self.arena)?;
        let [e_orig, cur_e, flags_stage, steps, saved_scratch, args_off, args_len, ex0, ex1, ex2, ex3] =
            f;
        let unfold_delta = (flags_stage & 1) != 0;
        let stage = flags_stage >> 4;
        let delta_bit = u32::from(unfold_delta);

        match stage {
            W_PROJ => {
                let VmVal::Word(sw) = val else {
                    self.arena.reset(saved_scratch);
                    return Err(ErrorKind::Other);
                };
                let sname = ex0;
                let idx = ex1;
                if let ExprView::LitStr(sidx) = self.exprs.view(&self.arena, sw)? {
                    if sname == self.nm_string && idx == 0 {
                        if let Some(exp) = self.expand_lit_str(sidx)? {
                            let (_, margs_off, margs_len) =
                                expr_ops::collect_app_spine(&mut self.arena, &self.exprs, exp)?;
                            if margs_len >= 1 {
                                let field0 = self.arena.get(margs_off)?;
                                return self.whnf_loop(
                                    e_orig,
                                    field0,
                                    unfold_delta,
                                    steps,
                                    saved_scratch,
                                    vm_depth,
                                );
                            }
                        }
                    }
                    return self.finish_whnf(e_orig, unfold_delta, cur_e, saved_scratch);
                }
                let (head, margs_off, margs_len) =
                    expr_ops::collect_app_spine(&mut self.arena, &self.exprs, sw)?;
                if let ExprView::Const { name, .. } = self.exprs.view(&self.arena, head)? {
                    if let Some(c_entry) = self.env.lookup(&self.arena, name)? {
                        if self.env.read_header(&self.arena, c_entry)?.kind == CONST_CTOR {
                            let c = self.env.read_ctor(&self.arena, c_entry)?;
                            if c.ind_name == sname && margs_len == c.num_params + c.num_fields {
                                let pos = c.num_params.checked_add(idx);
                                if let Some(p) = pos {
                                    if p < margs_len {
                                        let field = self.arena.get(margs_off + p)?;
                                        return self.whnf_loop(
                                            e_orig,
                                            field,
                                            unfold_delta,
                                            steps,
                                            saved_scratch,
                                            vm_depth,
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
                self.finish_whnf(e_orig, unfold_delta, cur_e, saved_scratch)
            }

            W_APP_HEAD => {
                let VmVal::Word(head_w) = val else {
                    self.arena.reset(saved_scratch);
                    return Err(ErrorKind::Other);
                };
                let orig_head = ex0;
                if matches!(self.exprs.view(&self.arena, head_w)?, ExprView::Lam { .. }) {
                    let red = self.beta_reduce_spine(head_w, args_off, args_len)?;
                    return self.whnf_loop(e_orig, red, unfold_delta, steps, saved_scratch, vm_depth);
                }
                if head_w != orig_head {
                    let rebuilt = self
                        .exprs
                        .mk_apps_arena(&mut self.arena, head_w, args_off, args_len)?;
                    return self.whnf_loop(
                        e_orig,
                        rebuilt,
                        unfold_delta,
                        steps,
                        saved_scratch,
                        vm_depth,
                    );
                }
                match self.whnf_app_const_head(
                    e_orig,
                    cur_e,
                    unfold_delta,
                    steps,
                    saved_scratch,
                    head_w,
                    args_off,
                    args_len,
                    vm_depth,
                )? {
                    WhnfAppStep::Continue(next_e) => self.whnf_loop(
                        e_orig,
                        next_e,
                        unfold_delta,
                        steps,
                        saved_scratch,
                        vm_depth,
                    ),
                    WhnfAppStep::Done(out) => Ok(out),
                }
            }

            W_QUOT_LIFT => {
                let VmVal::Word(major) = val else {
                    self.arena.reset(saved_scratch);
                    return Err(ErrorKind::Other);
                };
                let head = ex0;
                let m2 = self.arena.mark();
                let (mhead, margs_off, margs_len) =
                    expr_ops::collect_app_spine(&mut self.arena, &self.exprs, major)?;
                let reduced = if let ExprView::Const { name, .. } =
                    self.exprs.view(&self.arena, mhead)?
                {
                    let is_real_quot_mk = self.quot_initialized
                        && name == self.nm_quot_mk
                        && margs_len == 3
                        && if let Some(qm_entry) = self.env.lookup(&self.arena, name)? {
                            let qmh = self.env.read_header(&self.arena, qm_entry)?;
                            qmh.kind == CONST_QUOT && ((qmh.flags >> 8) & 3) == QUOT_KIND_MK
                        } else {
                            false
                        };
                    if is_real_quot_mk {
                        let f_arg = self.arena.get(args_off + 3)?;
                        let a_arg = self.arena.get(margs_off + 2)?;
                        let fa = self.exprs.mk_app(&mut self.arena, f_arg, a_arg)?;
                        Some(self.exprs.mk_apps_arena(
                            &mut self.arena,
                            fa,
                            args_off + 6,
                            args_len - 6,
                        )?)
                    } else {
                        None
                    }
                } else {
                    None
                };
                self.arena.reset(m2);
                if let Some(red) = reduced {
                    return self.whnf_loop(e_orig, red, unfold_delta, steps, saved_scratch, vm_depth);
                }
                if matches!(self.exprs.view(&self.arena, head)?, ExprView::Const { .. }) {
                    return self.whnf_app_try_delta_or_finish(
                        e_orig,
                        cur_e,
                        unfold_delta,
                        steps,
                        saved_scratch,
                        head,
                        args_off,
                        args_len,
                        vm_depth,
                    );
                }
                self.finish_whnf(e_orig, unfold_delta, cur_e, saved_scratch)
            }

            W_NAT_SUCC => {
                let VmVal::Word(a_w) = val else {
                    self.arena.reset(saved_scratch);
                    return Err(ErrorKind::Other);
                };
                if let ExprView::LitNat(sidx) = self.exprs.view(&self.arena, a_w)? {
                    let m2 = self.arena.mark();
                    let next_lit = (|| -> Result<Option<u32>, ErrorKind> {
                        let Some(v) =
                            BigNatSlice::from_interned_str(&mut self.arena, &self.pool, sidx)?
                        else {
                            return Ok(None);
                        };
                        let sv = BigNatSlice::add_u32(&mut self.arena, v, 1)?;
                        let sid =
                            BigNatSlice::to_interned_str(&mut self.arena, &mut self.pool, sv)?;
                        Ok(Some(self.exprs.mk_lit_nat_sid(&mut self.arena, sid)?))
                    })();
                    self.arena.reset(m2);
                    if let Some(red) = next_lit? {
                        return self.whnf_loop(
                            e_orig,
                            red,
                            unfold_delta,
                            steps,
                            saved_scratch,
                            vm_depth,
                        );
                    }
                }
                self.finish_whnf(e_orig, unfold_delta, cur_e, saved_scratch)
            }

            W_NAT_BIN_0 => {
                let VmVal::NatLit(b0, s0) = val else {
                    self.arena.reset(saved_scratch);
                    return Err(ErrorKind::Other);
                };
                let head = ex0;
                let op_name = ex1;
                if b0 != NAT_NONE {
                    let arg1 = self.arena.get(args_off + 1)?;
                    *vm_depth += 1;
                    self.stack.push_arr(
                        &mut self.arena,
                        &[
                            e_orig,
                            cur_e,
                            delta_bit | (W_NAT_BIN_1 << 4),
                            steps,
                            saved_scratch,
                            args_off,
                            args_len,
                            head,
                            op_name,
                            b0,
                            s0,
                            F_WHNF,
                        ],
                    )?;
                    return Ok(DispatchOut::PushAndRun(VmTask::EvalNatLit(arg1)));
                }
                if matches!(self.exprs.view(&self.arena, head)?, ExprView::Const { .. }) {
                    return self.whnf_app_try_delta_or_finish(
                        e_orig,
                        cur_e,
                        unfold_delta,
                        steps,
                        saved_scratch,
                        head,
                        args_off,
                        args_len,
                        vm_depth,
                    );
                }
                self.finish_whnf(e_orig, unfold_delta, cur_e, saved_scratch)
            }

            W_NAT_BIN_1 => {
                let VmVal::NatLit(b1, s1) = val else {
                    self.arena.reset(saved_scratch);
                    return Err(ErrorKind::Other);
                };
                let head = ex0;
                let op_name = ex1;
                let b0 = ex2;
                let s0 = ex3;
                if b1 != NAT_NONE {
                    if let Some(red) = self.eval_nat_bin_op(op_name, b0, s0, b1, s1)? {
                        return self.whnf_loop(
                            e_orig,
                            red,
                            unfold_delta,
                            steps,
                            saved_scratch,
                            vm_depth,
                        );
                    }
                }
                if matches!(self.exprs.view(&self.arena, head)?, ExprView::Const { .. }) {
                    return self.whnf_app_try_delta_or_finish(
                        e_orig,
                        cur_e,
                        unfold_delta,
                        steps,
                        saved_scratch,
                        head,
                        args_off,
                        args_len,
                        vm_depth,
                    );
                }
                self.finish_whnf(e_orig, unfold_delta, cur_e, saved_scratch)
            }

            W_REC_MAJOR => {
                let VmVal::Word(major) = val else {
                    self.arena.reset(saved_scratch);
                    return Err(ErrorKind::Other);
                };
                let rec_entry = ex0;
                let head = ex1;
                let rec = self.env.read_rec(&self.arena, rec_entry)?;
                if rec.is_k_target && rec.rules_len == 1 && rec.k_ctor_ret_ty != SENTINEL {
                    let rule0 = self.env.read_rec_rule(&self.arena, rec.rules_off, 0)?;
                    if rule0.num_fields == 0 {
                        *vm_depth += 1;
                        self.stack.push_arr(
                            &mut self.arena,
                            &[
                                e_orig,
                                cur_e,
                                delta_bit | (W_REC_K_INFER << 4),
                                steps,
                                saved_scratch,
                                args_off,
                                args_len,
                                rec_entry,
                                head,
                                major,
                                0,
                                F_WHNF,
                            ],
                        )?;
                        return Ok(DispatchOut::PushAndRun(VmTask::Infer(major)));
                    }
                }
                self.finish_rec_ctor_step(
                    e_orig,
                    cur_e,
                    unfold_delta,
                    steps,
                    saved_scratch,
                    args_off,
                    args_len,
                    rec_entry,
                    head,
                    major,
                    vm_depth,
                )
            }

            W_REC_K_INFER => {
                let VmVal::Word(maj_ty) = val else {
                    self.arena.reset(saved_scratch);
                    return Err(ErrorKind::Other);
                };
                let rec_entry = ex0;
                let head = ex1;
                let major = ex2;
                let rec = self.env.read_rec(&self.arena, rec_entry)?;
                let ExprView::Const { ls_off, ls_len, .. } = self.exprs.view(&self.arena, head)?
                else {
                    return self.finish_whnf(e_orig, unfold_delta, cur_e, saved_scratch);
                };
                let mut exp_ty = expr_ops::subst_expr_levels(
                    &mut self.arena,
                    &mut self.levels,
                    &mut self.exprs,
                    &mut self.stack,
                &mut self.dag_scratch,
                    rec.k_ctor_ret_ty,
                    rec.lparams_off,
                    rec.lparams_len,
                    ls_off,
                    ls_len,
                )?;
                exp_ty = self
                    .exprs
                    .mk_apps_arena(&mut self.arena, exp_ty, args_off, rec.num_params)?;
                *vm_depth += 1;
                self.stack.push_arr(
                    &mut self.arena,
                    &[
                        e_orig,
                        cur_e,
                        delta_bit | (W_REC_K_WHNF << 4),
                        steps,
                        saved_scratch,
                        args_off,
                        args_len,
                        rec_entry,
                        head,
                        major,
                        maj_ty,
                        F_WHNF,
                    ],
                )?;
                Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                    e: exp_ty,
                    unfold_delta: true,
                }))
            }

            W_REC_K_WHNF => {
                let VmVal::Word(exp_ty_w) = val else {
                    self.arena.reset(saved_scratch);
                    return Err(ErrorKind::Other);
                };
                let rec_entry = ex0;
                let head = ex1;
                let major = ex2;
                let maj_ty = ex3;
                *vm_depth += 1;
                self.stack.push_arr(
                    &mut self.arena,
                    &[
                        e_orig,
                        cur_e,
                        delta_bit | (W_REC_K_DEFEQ << 4),
                        steps,
                        saved_scratch,
                        args_off,
                        args_len,
                        rec_entry,
                        head,
                        major,
                        maj_ty,
                        F_WHNF,
                    ],
                )?;
                Ok(DispatchOut::PushAndRun(VmTask::DefEq {
                    a: maj_ty,
                    b: exp_ty_w,
                }))
            }

            W_REC_K_DEFEQ => {
                let VmVal::Word(eq) = val else {
                    self.arena.reset(saved_scratch);
                    return Err(ErrorKind::Other);
                };
                let rec_entry = ex0;
                let head = ex1;
                let major = ex2;
                if eq != 0 {
                    let rec = self.env.read_rec(&self.arena, rec_entry)?;
                    let rule0 = self.env.read_rec_rule(&self.arena, rec.rules_off, 0)?;
                    let ExprView::Const { ls_off, ls_len, .. } =
                        self.exprs.view(&self.arena, head)?
                    else {
                        return self.finish_whnf(e_orig, unfold_delta, cur_e, saved_scratch);
                    };
                    let prefix_len = rec.num_params + rec.num_motives + rec.num_minors;
                    let major_idx = prefix_len + rec.num_indices;
                    let rhs = expr_ops::subst_expr_levels(
                        &mut self.arena,
                        &mut self.levels,
                        &mut self.exprs,
                        &mut self.stack,
                &mut self.dag_scratch,
                        rule0.rhs,
                        rec.lparams_off,
                        rec.lparams_len,
                        ls_off,
                        ls_len,
                    )?;
                    let extra_len = args_len - major_idx - 1;
                    let total_args = prefix_len
                        .checked_add(extra_len)
                        .ok_or(ErrorKind::ArenaOom)?;
                    let m_k = self.arena.mark();
                    let red_res = (|| -> Result<u32, ErrorKind> {
                        let rec_args_off = self.arena.alloc_scratch(total_args)?;
                        if prefix_len > 0 {
                            self.arena
                                .copy_within_words(args_off, rec_args_off, prefix_len)?;
                        }
                        if extra_len > 0 {
                            self.arena.copy_within_words(
                                args_off + major_idx + 1,
                                rec_args_off + prefix_len,
                                extra_len,
                            )?;
                        }
                        self.beta_reduce_spine(rhs, rec_args_off, total_args)
                    })();
                    self.arena.reset(m_k);
                    let reduced = red_res?;
                    return self.whnf_loop(e_orig, reduced, unfold_delta, steps, saved_scratch, vm_depth);
                }
                self.finish_rec_ctor_step(
                    e_orig,
                    cur_e,
                    unfold_delta,
                    steps,
                    saved_scratch,
                    args_off,
                    args_len,
                    rec_entry,
                    head,
                    major,
                    vm_depth,
                )
            }

            W_REC_SETA_INFER => {
                let rec_entry = ex0;
                let head = ex1;
                let major = ex2;
                let ind_entry = ex3;
                let VmVal::Word(maj_ty) = val else {
                    return self.whnf_app_try_delta_or_finish(
                        e_orig,
                        cur_e,
                        unfold_delta,
                        steps,
                        saved_scratch,
                        head,
                        args_off,
                        args_len,
                        vm_depth,
                    );
                };
                if *vm_depth >= MAX_VM_DEPTH {
                    return Err(ErrorKind::StackOverflow);
                }
                *vm_depth += 1;
                self.stack.push_arr(
                    &mut self.arena,
                    &[
                        e_orig,
                        cur_e,
                        delta_bit | (W_REC_SETA_WHNF << 4),
                        steps,
                        saved_scratch,
                        args_off,
                        args_len,
                        rec_entry,
                        head,
                        major,
                        ind_entry,
                        F_WHNF,
                    ],
                )?;
                Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                    e: maj_ty,
                    unfold_delta: true,
                }))
            }

            W_REC_SETA_WHNF => {
                let rec_entry = ex0;
                let head = ex1;
                let major = ex2;
                let ind_entry = ex3;
                let VmVal::Word(maj_ty_w) = val else {
                    return self.whnf_app_try_delta_or_finish(
                        e_orig,
                        cur_e,
                        unfold_delta,
                        steps,
                        saved_scratch,
                        head,
                        args_off,
                        args_len,
                        vm_depth,
                    );
                };
                let rec = self.env.read_rec(&self.arena, rec_entry)?;
                let ind = self.env.read_induct(&self.arena, ind_entry)?;
                let ExprView::Const {
                    ls_off: rec_ls_off,
                    ls_len: rec_ls_len,
                    ..
                } = self.exprs.view(&self.arena, head)?
                else {
                    return self.finish_whnf(e_orig, unfold_delta, cur_e, saved_scratch);
                };
                let m2 = self.arena.mark();
                let reduced_opt = (|| -> Result<Option<u32>, ErrorKind> {
                    let (ty_head, _, ty_args_len) =
                        expr_ops::collect_app_spine(&mut self.arena, &self.exprs, maj_ty_w)?;
                    let ExprView::Const {
                        name: ty_name,
                        ls_off: ty_ls_off,
                        ls_len: ty_ls_len,
                    } = self.exprs.view(&self.arena, ty_head)?
                    else {
                        return Ok(None);
                    };
                    if ty_name != ind.name || ty_args_len != ind.num_params {
                        return Ok(None);
                    }
                    // Block Prop instantiation (e.g. PUnit.{0} : Prop) while allowing Sort 1 / Sort u!
                    let inst_sort = level::subst_level_arena(
                        &mut self.arena,
                        &mut self.levels,
                        &mut self.stack,
                        ind.sort_level,
                        ind.lparams_off,
                        ind.lparams_len,
                        ty_ls_off,
                        ty_ls_len,
                    )?;
                    let norm_sort = level::normalize(
                        &mut self.arena,
                        &mut self.levels,
                        &mut self.stack,
                        inst_sort,
                    )?;
                    if self.levels.is_zero(&self.arena, norm_sort)? {
                        return Ok(None);
                    }
                    let ctor_name = self.arena.get(ind.ctors_off)?;
                    let Some(c_entry) = self.env.lookup(&self.arena, ctor_name)? else {
                        return Ok(None);
                    };
                    let ctor = self.env.read_ctor(&self.arena, c_entry)?;
                    let mut found_rule = None;
                    let mut ri = 0u32;
                    while ri < rec.rules_len {
                        let rule = self.env.read_rec_rule(&self.arena, rec.rules_off, ri)?;
                        if rule.ctor_name == ctor_name {
                            found_rule = Some(rule);
                            break;
                        }
                        ri += 1;
                    }
                    let Some(rule) = found_rule else {
                        return Ok(None);
                    };
                    if ctor.num_fields != rule.num_fields {
                        return Ok(None);
                    }
                    let prefix_len = rec.num_params + rec.num_motives + rec.num_minors;
                    let major_idx = prefix_len + rec.num_indices;
                    let rhs = expr_ops::subst_expr_levels(
                        &mut self.arena,
                        &mut self.levels,
                        &mut self.exprs,
                        &mut self.stack,
                &mut self.dag_scratch,
                        rule.rhs,
                        rec.lparams_off,
                        rec.lparams_len,
                        rec_ls_off,
                        rec_ls_len,
                    )?;
                    let extra_len = args_len - major_idx - 1;
                    let total_args = prefix_len
                        .checked_add(ctor.num_fields)
                        .and_then(|v| v.checked_add(extra_len))
                        .ok_or(ErrorKind::ArenaOom)?;
                    let rec_args_off = self.arena.alloc_scratch(total_args)?;
                    if prefix_len > 0 {
                        self.arena
                            .copy_within_words(args_off, rec_args_off, prefix_len)?;
                    }
                    let mut fi = 0u32;
                    while fi < ctor.num_fields {
                        let proj_e = self
                            .exprs
                            .mk_proj(&mut self.arena, ind.name, fi, major)?;
                        self.arena.set(rec_args_off + prefix_len + fi, proj_e)?;
                        fi += 1;
                    }
                    if extra_len > 0 {
                        self.arena.copy_within_words(
                            args_off + major_idx + 1,
                            rec_args_off + prefix_len + ctor.num_fields,
                            extra_len,
                        )?;
                    }
                    let reduced = self.beta_reduce_spine(rhs, rec_args_off, total_args)?;
                    Ok(Some(reduced))
                })();
                self.arena.reset(m2);
                if let Some(red) = reduced_opt? {
                    return self.whnf_loop(e_orig, red, unfold_delta, steps, saved_scratch, vm_depth);
                }
                self.whnf_app_try_delta_or_finish(
                    e_orig,
                    cur_e,
                    unfold_delta,
                    steps,
                    saved_scratch,
                    head,
                    args_off,
                    args_len,
                    vm_depth,
                )
            }

            _ => {
                self.arena.reset(saved_scratch);
                Err(ErrorKind::StackOverflow)
            }
        }
    }

    fn resume_defeq(&mut self, val: VmVal, vm_depth: &mut u32) -> Result<DispatchOut, ErrorKind> {
        let f = self.stack.pop_arr::<12>(&self.arena)?;
        let [a_orig, b_orig, t, s, sf, delta_steps, saved_scratch, e0, e1, e2, e3, e4] = f;
        let stage = sf & DE_STAGE_MASK;

        match stage {
            DE_WHNF_A => {
                let VmVal::Word(nt) = val else {
                    self.arena.reset(saved_scratch);
                    return Err(ErrorKind::Other);
                };
                if self.is_whnf_irreducible(b_orig, false)? {
                    return self.defeq_after_whnf_core(
                        a_orig,
                        b_orig,
                        nt,
                        b_orig,
                        delta_steps,
                        saved_scratch,
                        vm_depth,
                    );
                }
                self.push_defeq_and_run(
                    a_orig,
                    b_orig,
                    nt,
                    s,
                    DE_WHNF_B,
                    delta_steps,
                    saved_scratch,
                    0,
                    0,
                    0,
                    0,
                    0,
                    VmTask::Whnf {
                        e: b_orig,
                        unfold_delta: false,
                    },
                    vm_depth,
                )
            }

            DE_WHNF_B => {
                let VmVal::Word(ns) = val else {
                    self.arena.reset(saved_scratch);
                    return Err(ErrorKind::Other);
                };
                self.defeq_after_whnf_core(
                    a_orig,
                    b_orig,
                    t,
                    ns,
                    delta_steps,
                    saved_scratch,
                    vm_depth,
                )
            }

            DE_PI_INFER_T => match val {
                VmVal::ErrCaught => {
                    self.defeq_lazy_delta_step(a_orig, b_orig, t, s, delta_steps, saved_scratch, vm_depth)
                }
                VmVal::Word(t_ty) => self.push_defeq_and_run(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    DE_PI_INFER_TTY,
                    delta_steps,
                    saved_scratch,
                    t_ty,
                    0,
                    0,
                    0,
                    0,
                    VmTask::Infer(t_ty),
                    vm_depth,
                ),
                _ => Err(ErrorKind::Other),
            },

            DE_PI_INFER_TTY => match val {
                VmVal::ErrCaught => {
                    self.defeq_lazy_delta_step(a_orig, b_orig, t, s, delta_steps, saved_scratch, vm_depth)
                }
                VmVal::Word(t_ty_ty) => self.push_defeq_and_run(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    DE_PI_WHNF_TTY,
                    delta_steps,
                    saved_scratch,
                    e0,
                    0,
                    0,
                    0,
                    0,
                    VmTask::Whnf {
                        e: t_ty_ty,
                        unfold_delta: true,
                    },
                    vm_depth,
                ),
                _ => Err(ErrorKind::Other),
            },

            DE_PI_WHNF_TTY => match val {
                VmVal::ErrCaught => {
                    self.defeq_lazy_delta_step(a_orig, b_orig, t, s, delta_steps, saved_scratch, vm_depth)
                }
                VmVal::Word(w) => {
                    let is_p = match self.exprs.view(&self.arena, w)? {
                        ExprView::Sort(l) => {
                            let nl = level::normalize(
                                &mut self.arena,
                                &mut self.levels,
                                &mut self.stack,
                                l,
                            )?;
                            self.levels.is_zero(&self.arena, nl)?
                        }
                        _ => false,
                    };
                    if is_p {
                        self.push_defeq_and_run(
                            a_orig,
                            b_orig,
                            t,
                            s,
                            DE_PI_INFER_S,
                            delta_steps,
                            saved_scratch,
                            e0,
                            0,
                            0,
                            0,
                            0,
                            VmTask::Infer(s),
                            vm_depth,
                        )
                    } else {
                        self.defeq_lazy_delta_step(
                            a_orig,
                            b_orig,
                            t,
                            s,
                            delta_steps,
                            saved_scratch,
                            vm_depth,
                        )
                    }
                }
                _ => Err(ErrorKind::Other),
            },

            DE_PI_INFER_S => match val {
                VmVal::ErrCaught => {
                    self.defeq_lazy_delta_step(a_orig, b_orig, t, s, delta_steps, saved_scratch, vm_depth)
                }
                VmVal::Word(s_ty) => self.push_defeq_and_run(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    DE_PI_CHECK_TY,
                    delta_steps,
                    saved_scratch,
                    0,
                    0,
                    0,
                    0,
                    0,
                    VmTask::DefEq { a: e0, b: s_ty },
                    vm_depth,
                ),
                _ => Err(ErrorKind::Other),
            },

            DE_PI_CHECK_TY => {
                let VmVal::Word(eq) = val else {
                    return Err(ErrorKind::Other);
                };
                if eq != 0 {
                    self.finish_defeq(a_orig, b_orig, saved_scratch, true)
                } else {
                    self.defeq_lazy_delta_step(
                        a_orig,
                        b_orig,
                        t,
                        s,
                        delta_steps,
                        saved_scratch,
                        vm_depth,
                    )
                }
            }

            DE_BINDER_DOM => {
                let VmVal::Word(eq) = val else {
                    return Err(ErrorKind::Other);
                };
                if eq == 0 {
                    return self.finish_defeq(a_orig, b_orig, saved_scratch, false);
                }
                let ty1 = e0;
                let b1 = e1;
                let b2 = e2;
                let saved_lctx = self.lctx.len();
                let (fid, fexpr) = self.lctx_fvar()?;
                self.lctx.push(&mut self.arena, fid, ty1, SENTINEL)?;
                let nb1 = expr_ops::instantiate1(
                    &mut self.arena,
                    &mut self.exprs,
                    &mut self.stack,
                &mut self.dag_scratch,
                    b1,
                    fexpr,
                )?;
                let nb2 = expr_ops::instantiate1(
                    &mut self.arena,
                    &mut self.exprs,
                    &mut self.stack,
                &mut self.dag_scratch,
                    b2,
                    fexpr,
                )?;
                self.push_defeq_and_run(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    DE_BINDER_BODY | DE_FLAG_LCTX_PUSHED,
                    delta_steps,
                    saved_scratch,
                    0,
                    0,
                    0,
                    0,
                    saved_lctx,
                    VmTask::DefEq { a: nb1, b: nb2 },
                    vm_depth,
                )
            }

            DE_BINDER_BODY => {
                self.lctx.pop_to(&mut self.arena, e4)?;
                let VmVal::Word(eq) = val else {
                    return Err(ErrorKind::Other);
                };
                self.finish_defeq(a_orig, b_orig, saved_scratch, eq != 0)
            }

            DE_DELTA_SAME_ARG => {
                let VmVal::Word(eq) = val else {
                    return Err(ErrorKind::Other);
                };
                let at_off = e0;
                let as_off = e1;
                let len = e2;
                let idx = e3;
                if eq != 0 {
                    let next_idx = idx + 1;
                    if next_idx >= len {
                        return self.finish_defeq(a_orig, b_orig, saved_scratch, true);
                    }
                    let ax = self.arena.get(at_off + next_idx)?;
                    let bx = self.arena.get(as_off + next_idx)?;
                    return self.push_defeq_and_run(
                        a_orig,
                        b_orig,
                        t,
                        s,
                        DE_DELTA_SAME_ARG,
                        delta_steps,
                        saved_scratch,
                        at_off,
                        as_off,
                        len,
                        next_idx,
                        0,
                        VmTask::DefEq { a: ax, b: bx },
                        vm_depth,
                    );
                }
                // Speculative same-head arg match failed -> unfold by priority
                self.arena.reset(saved_scratch);
                let Some(p1) = self.head_and_delta_priority(t)?.1 else {
                    return self.defeq_structural_step(
                        a_orig,
                        b_orig,
                        t,
                        s,
                        delta_steps,
                        saved_scratch,
                        vm_depth,
                    );
                };
                let Some(p2) = self.head_and_delta_priority(s)?.1 else {
                    return self.defeq_structural_step(
                        a_orig,
                        b_orig,
                        t,
                        s,
                        delta_steps,
                        saved_scratch,
                        vm_depth,
                    );
                };
                self.defeq_unfold_by_prio(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    p1,
                    p2,
                    delta_steps,
                    saved_scratch,
                    vm_depth,
                )
            }

            DE_DELTA_T => {
                let VmVal::Word(nt) = val else {
                    return Err(ErrorKind::Other);
                };
                self.defeq_lazy_delta_step(a_orig, b_orig, nt, s, delta_steps, saved_scratch, vm_depth)
            }

            DE_DELTA_S => {
                let VmVal::Word(ns) = val else {
                    return Err(ErrorKind::Other);
                };
                self.defeq_lazy_delta_step(a_orig, b_orig, t, ns, delta_steps, saved_scratch, vm_depth)
            }

            DE_DELTA_BOTH_T => {
                let VmVal::Word(nt) = val else {
                    return Err(ErrorKind::Other);
                };
                let ns_unfolded = e0;
                self.push_defeq_and_run(
                    a_orig,
                    b_orig,
                    nt,
                    s,
                    DE_DELTA_S,
                    delta_steps,
                    saved_scratch,
                    0,
                    0,
                    0,
                    0,
                    0,
                    VmTask::Whnf {
                        e: ns_unfolded,
                        unfold_delta: false,
                    },
                    vm_depth,
                )
            }

            DE_NAT_0 => {
                let VmVal::NatLit(b0, s0) = val else {
                    return Err(ErrorKind::Other);
                };
                if b0 != NAT_NONE {
                    return self.push_defeq_and_run(
                        a_orig,
                        b_orig,
                        t,
                        s,
                        DE_NAT_1,
                        delta_steps,
                        saved_scratch,
                        b0,
                        s0,
                        0,
                        0,
                        0,
                        VmTask::EvalNatLit(s),
                        vm_depth,
                    );
                }
                if let Some((pl, arg)) = self.try_nat_lit_succ_pair(t, s)? {
                    return self.push_defeq_and_run(
                        a_orig,
                        b_orig,
                        t,
                        s,
                        DE_TAIL_RETURN,
                        delta_steps,
                        saved_scratch,
                        0,
                        0,
                        0,
                        0,
                        0,
                        VmTask::DefEq { a: pl, b: arg },
                        vm_depth,
                    );
                }
                if let Some((pl, arg)) = self.try_nat_lit_succ_pair(s, t)? {
                    return self.push_defeq_and_run(
                        a_orig,
                        b_orig,
                        t,
                        s,
                        DE_TAIL_RETURN,
                        delta_steps,
                        saved_scratch,
                        0,
                        0,
                        0,
                        0,
                        0,
                        VmTask::DefEq { a: pl, b: arg },
                        vm_depth,
                    );
                }
                self.defeq_structural_after_nat(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    delta_steps,
                    saved_scratch,
                    vm_depth,
                )
            }

            DE_NAT_1 => {
                let VmVal::NatLit(b1, s1) = val else {
                    return Err(ErrorKind::Other);
                };
                let b0 = e0;
                let s0 = e1;
                if b1 != NAT_NONE {
                    let m2 = self.arena.mark();
                    let eq_opt = (|| -> Result<Option<bool>, ErrorKind> {
                        let Some(nt) = self.build_bignat_from_eval(b0, s0)? else {
                            return Ok(None);
                        };
                        let Some(ns) = self.build_bignat_from_eval(b1, s1)? else {
                            return Ok(None);
                        };
                        Ok(Some(BigNatSlice::cmp(&self.arena, nt, ns)? == Ordering::Equal))
                    })();
                    self.arena.reset(m2);
                    if let Some(eq) = eq_opt? {
                        return self.finish_defeq(a_orig, b_orig, saved_scratch, eq);
                    }
                }
                if let Some((pl, arg)) = self.try_nat_lit_succ_pair(t, s)? {
                    return self.push_defeq_and_run(
                        a_orig,
                        b_orig,
                        t,
                        s,
                        DE_TAIL_RETURN,
                        delta_steps,
                        saved_scratch,
                        0,
                        0,
                        0,
                        0,
                        0,
                        VmTask::DefEq { a: pl, b: arg },
                        vm_depth,
                    );
                }
                if let Some((pl, arg)) = self.try_nat_lit_succ_pair(s, t)? {
                    return self.push_defeq_and_run(
                        a_orig,
                        b_orig,
                        t,
                        s,
                        DE_TAIL_RETURN,
                        delta_steps,
                        saved_scratch,
                        0,
                        0,
                        0,
                        0,
                        0,
                        VmTask::DefEq { a: pl, b: arg },
                        vm_depth,
                    );
                }
                self.defeq_structural_after_nat(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    delta_steps,
                    saved_scratch,
                    vm_depth,
                )
            }

            DE_LAM_ETA_INFER => match val {
                VmVal::ErrCaught => self.finish_defeq(a_orig, b_orig, saved_scratch, false),
                VmVal::Word(other_ty) => self.push_defeq_and_run(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    DE_LAM_ETA_WHNF,
                    delta_steps,
                    saved_scratch,
                    e0,
                    e1,
                    e2,
                    0,
                    0,
                    VmTask::Whnf {
                        e: other_ty,
                        unfold_delta: true,
                    },
                    vm_depth,
                ),
                _ => Err(ErrorKind::Other),
            },

            DE_LAM_ETA_WHNF => {
                let VmVal::Word(other_ty_w) = val else {
                    return Err(ErrorKind::Other);
                };
                let ExprView::Forall { ty: o_dom, .. } =
                    self.exprs.view(&self.arena, other_ty_w)?
                else {
                    return self.finish_defeq(a_orig, b_orig, saved_scratch, false);
                };
                self.push_defeq_and_run(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    DE_LAM_ETA_DOM,
                    delta_steps,
                    saved_scratch,
                    e0,
                    e1,
                    e2,
                    0,
                    0,
                    VmTask::DefEq { a: e0, b: o_dom },
                    vm_depth,
                )
            }

            DE_LAM_ETA_DOM => {
                let VmVal::Word(eq) = val else {
                    return Err(ErrorKind::Other);
                };
                if eq == 0 {
                    return self.finish_defeq(a_orig, b_orig, saved_scratch, false);
                }
                let ty = e0;
                let body = e1;
                let other = e2;
                let saved_lctx = self.lctx.len();
                let (fid, fexpr) = self.lctx_fvar()?;
                self.lctx.push(&mut self.arena, fid, ty, SENTINEL)?;
                let lhs = expr_ops::instantiate1(
                    &mut self.arena,
                    &mut self.exprs,
                    &mut self.stack,
                &mut self.dag_scratch,
                    body,
                    fexpr,
                )?;
                let rhs = self.exprs.mk_app(&mut self.arena, other, fexpr)?;
                self.push_defeq_and_run(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    DE_LAM_ETA_BODY | DE_FLAG_LCTX_PUSHED,
                    delta_steps,
                    saved_scratch,
                    0,
                    0,
                    0,
                    0,
                    saved_lctx,
                    VmTask::DefEq { a: lhs, b: rhs },
                    vm_depth,
                )
            }

            DE_LAM_ETA_BODY => {
                self.lctx.pop_to(&mut self.arena, e4)?;
                let VmVal::Word(eq) = val else {
                    return Err(ErrorKind::Other);
                };
                self.finish_defeq(a_orig, b_orig, saved_scratch, eq != 0)
            }

            DE_PROJ_EQ => {
                let VmVal::Word(eq) = val else {
                    return Err(ErrorKind::Other);
                };
                if eq != 0 {
                    self.finish_defeq(a_orig, b_orig, saved_scratch, true)
                } else {
                    self.defeq_structural_after_proj(
                        a_orig,
                        b_orig,
                        t,
                        s,
                        delta_steps,
                        saved_scratch,
                        vm_depth,
                    )
                }
            }

            DE_APP_HEAD => {
                let VmVal::Word(eq) = val else {
                    return Err(ErrorKind::Other);
                };
                if eq == 0 {
                    self.arena.reset(saved_scratch);
                    return self.defeq_try_struct_eta(
                        a_orig,
                        b_orig,
                        t,
                        s,
                        delta_steps,
                        saved_scratch,
                        false,
                        vm_depth,
                    );
                }
                let at_off = e0;
                let as_off = e1;
                let len = e2;
                if len == 0 {
                    return self.finish_defeq(a_orig, b_orig, saved_scratch, true);
                }
                let ax = self.arena.get(at_off)?;
                let bx = self.arena.get(as_off)?;
                self.push_defeq_and_run(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    DE_APP_ARG,
                    delta_steps,
                    saved_scratch,
                    at_off,
                    as_off,
                    len,
                    0,
                    0,
                    VmTask::DefEq { a: ax, b: bx },
                    vm_depth,
                )
            }

            DE_APP_ARG => {
                let VmVal::Word(eq) = val else {
                    return Err(ErrorKind::Other);
                };
                if eq == 0 {
                    self.arena.reset(saved_scratch);
                    return self.defeq_try_struct_eta(
                        a_orig,
                        b_orig,
                        t,
                        s,
                        delta_steps,
                        saved_scratch,
                        false,
                        vm_depth,
                    );
                }
                let at_off = e0;
                let as_off = e1;
                let len = e2;
                let next_idx = e3 + 1;
                if next_idx >= len {
                    return self.finish_defeq(a_orig, b_orig, saved_scratch, true);
                }
                let ax = self.arena.get(at_off + next_idx)?;
                let bx = self.arena.get(as_off + next_idx)?;
                self.push_defeq_and_run(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    DE_APP_ARG,
                    delta_steps,
                    saved_scratch,
                    at_off,
                    as_off,
                    len,
                    next_idx,
                    0,
                    VmTask::DefEq { a: ax, b: bx },
                    vm_depth,
                )
            }

            DE_SETA_INFER_C => {
                let side1 = (sf & DE_FLAG_SETA_SIDE1) != 0;
                match val {
                    VmVal::ErrCaught => {
                        if !side1 {
                            self.defeq_try_struct_eta(
                                a_orig,
                                b_orig,
                                t,
                                s,
                                delta_steps,
                                saved_scratch,
                                true,
                                vm_depth,
                            )
                        } else {
                            self.finish_defeq(a_orig, b_orig, saved_scratch, false)
                        }
                    }
                    VmVal::Word(c_ty) => {
                        let other = if !side1 { s } else { t };
                        let next_sf = DE_SETA_INFER_O | if side1 { DE_FLAG_SETA_SIDE1 } else { 0 };
                        self.push_defeq_and_run(
                            a_orig,
                            b_orig,
                            t,
                            s,
                            next_sf,
                            delta_steps,
                            saved_scratch,
                            e0,
                            e1,
                            e2,
                            e3,
                            c_ty,
                            VmTask::Infer(other),
                            vm_depth,
                        )
                    }
                    _ => Err(ErrorKind::Other),
                }
            }

            DE_SETA_INFER_O => {
                let side1 = (sf & DE_FLAG_SETA_SIDE1) != 0;
                match val {
                    VmVal::ErrCaught => {
                        if !side1 {
                            self.defeq_try_struct_eta(
                                a_orig,
                                b_orig,
                                t,
                                s,
                                delta_steps,
                                saved_scratch,
                                true,
                                vm_depth,
                            )
                        } else {
                            self.finish_defeq(a_orig, b_orig, saved_scratch, false)
                        }
                    }
                    VmVal::Word(o_ty) => {
                        let next_sf = DE_SETA_TY_EQ | if side1 { DE_FLAG_SETA_SIDE1 } else { 0 };
                        self.push_defeq_and_run(
                            a_orig,
                            b_orig,
                            t,
                            s,
                            next_sf,
                            delta_steps,
                            saved_scratch,
                            e0,
                            e1,
                            e2,
                            e3,
                            0,
                            VmTask::DefEq { a: e4, b: o_ty },
                            vm_depth,
                        )
                    }
                    _ => Err(ErrorKind::Other),
                }
            }

            DE_SETA_TY_EQ => {
                let side1 = (sf & DE_FLAG_SETA_SIDE1) != 0;
                let VmVal::Word(eq) = val else {
                    return Err(ErrorKind::Other);
                };
                if eq == 0 {
                    if !side1 {
                        return self.defeq_try_struct_eta(
                            a_orig,
                            b_orig,
                            t,
                            s,
                            delta_steps,
                            saved_scratch,
                            true,
                            vm_depth,
                        );
                    }
                    return self.finish_defeq(a_orig, b_orig, saved_scratch, false);
                }
                let args_off = e0;
                let num_params = e1;
                let num_fields = e2;
                let ind_name = e3;
                if num_fields == 0 {
                    return self.finish_defeq(a_orig, b_orig, saved_scratch, true);
                }
                let other = if !side1 { s } else { t };
                let field_val = self.arena.get(args_off + num_params)?;
                let proj = self.exprs.mk_proj(&mut self.arena, ind_name, 0, other)?;
                let next_sf = DE_SETA_FIELD | if side1 { DE_FLAG_SETA_SIDE1 } else { 0 };
                self.push_defeq_and_run(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    next_sf,
                    delta_steps,
                    saved_scratch,
                    args_off,
                    num_params,
                    num_fields,
                    ind_name,
                    0,
                    VmTask::DefEq {
                        a: field_val,
                        b: proj,
                    },
                    vm_depth,
                )
            }

            DE_SETA_FIELD => {
                let side1 = (sf & DE_FLAG_SETA_SIDE1) != 0;
                let VmVal::Word(eq) = val else {
                    return Err(ErrorKind::Other);
                };
                if eq == 0 {
                    if !side1 {
                        return self.defeq_try_struct_eta(
                            a_orig,
                            b_orig,
                            t,
                            s,
                            delta_steps,
                            saved_scratch,
                            true,
                            vm_depth,
                        );
                    }
                    return self.finish_defeq(a_orig, b_orig, saved_scratch, false);
                }
                let args_off = e0;
                let num_params = e1;
                let num_fields = e2;
                let ind_name = e3;
                let next_fi = e4 + 1;
                if next_fi >= num_fields {
                    return self.finish_defeq(a_orig, b_orig, saved_scratch, true);
                }
                let other = if !side1 { s } else { t };
                let field_val = self.arena.get(args_off + num_params + next_fi)?;
                let proj = self
                    .exprs
                    .mk_proj(&mut self.arena, ind_name, next_fi, other)?;
                let next_sf = DE_SETA_FIELD | if side1 { DE_FLAG_SETA_SIDE1 } else { 0 };
                self.push_defeq_and_run(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    next_sf,
                    delta_steps,
                    saved_scratch,
                    args_off,
                    num_params,
                    num_fields,
                    ind_name,
                    next_fi,
                    VmTask::DefEq {
                        a: field_val,
                        b: proj,
                    },
                    vm_depth,
                )
            }

            DE_TAIL_RETURN => {
                let VmVal::Word(eq) = val else {
                    return Err(ErrorKind::Other);
                };
                self.finish_defeq(a_orig, b_orig, saved_scratch, eq != 0)
            }

            DE_TEL_DOM => {
                let VmVal::Word(eq) = val else {
                    self.lctx.pop_to(&mut self.arena, e4)?;
                    return Err(ErrorKind::Other);
                };
                let tel_off = e0;
                let count = e1;
                let idx = e2;
                let inst_t1 = e3;
                let saved_lctx = e4;
                if eq == 0 {
                    self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                    return self.finish_defeq(a_orig, b_orig, saved_scratch, false);
                }
                let (fid, fexpr) = self.lctx_fvar()?;
                self.lctx.push(&mut self.arena, fid, inst_t1, SENTINEL)?;
                let fexprs_off = self.arena.get(tel_off + 2)?;
                self.arena.set(fexprs_off + idx, fexpr)?;
                self.defeq_binder_tel_step(
                    a_orig,
                    b_orig,
                    t,
                    s,
                    tel_off,
                    count,
                    idx + 1,
                    saved_lctx,
                    delta_steps,
                    saved_scratch,
                    vm_depth,
                )
            }

            _ => {
                self.arena.reset(saved_scratch);
                Err(ErrorKind::StackOverflow)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn infer_app_spine_step(
        &mut self,
        e: u32,
        args_off: u32,
        args_len: u32,
        mut cur_ty: u32,
        mut arg_idx: u32,
        mut subst_start: u32,
        saved_scratch: u32,
        vm_depth: &mut u32,
    ) -> Result<DispatchOut, ErrorKind> {
        loop {
            if arg_idx >= args_len {
                let res = if arg_idx > subst_start {
                    expr_ops::instantiate_many_rev(
                        &mut self.arena,
                        &mut self.exprs,
                        &mut self.stack,
                        &mut self.dag_scratch,
                        cur_ty,
                        args_off + subst_start,
                        arg_idx - subst_start,
                    )?
                } else {
                    cur_ty
                };
                self.arena.reset(saved_scratch);
                self.store_infer_cache(e, res)?;
                return Ok(DispatchOut::Return(VmVal::Word(res)));
            }

            if let ExprView::Forall { ty: dom, body, .. } = self.exprs.view(&self.arena, cur_ty)? {
                let expected_dom = if arg_idx > subst_start {
                    expr_ops::instantiate_many_rev(
                        &mut self.arena,
                        &mut self.exprs,
                        &mut self.stack,
                        &mut self.dag_scratch,
                        dom,
                        args_off + subst_start,
                        arg_idx - subst_start,
                    )?
                } else {
                    dom
                };
                let arg_e = self.arena.get(args_off + arg_idx)?;
                if let Some(arg_ty) = self.try_infer_fast(arg_e)? {
                    if arg_ty == expected_dom {
                        cur_ty = body;
                        arg_idx += 1;
                        continue;
                    }
                    if *vm_depth >= MAX_VM_DEPTH {
                        self.arena.reset(saved_scratch);
                        return Err(ErrorKind::StackOverflow);
                    }
                    *vm_depth += 1;
                    self.stack.push_arr(
                        &mut self.arena,
                        &[
                            e,
                            args_off,
                            args_len,
                            body,
                            arg_idx,
                            subst_start,
                            expected_dom,
                            3,
                            saved_scratch,
                            F_INFER_APP_SPINE,
                        ],
                    )?;
                    return Ok(DispatchOut::PushAndRun(VmTask::DefEq {
                        a: arg_ty,
                        b: expected_dom,
                    }));
                }
                if *vm_depth >= MAX_VM_DEPTH {
                    self.arena.reset(saved_scratch);
                    return Err(ErrorKind::StackOverflow);
                }
                *vm_depth += 1;
                self.stack.push_arr(
                    &mut self.arena,
                    &[
                        e,
                        args_off,
                        args_len,
                        body,
                        arg_idx,
                        subst_start,
                        expected_dom,
                        2,
                        saved_scratch,
                        F_INFER_APP_SPINE,
                    ],
                )?;
                return Ok(DispatchOut::PushAndRun(VmTask::Infer(arg_e)));
            }

            if arg_idx > subst_start {
                cur_ty = expr_ops::instantiate_many_rev(
                    &mut self.arena,
                    &mut self.exprs,
                    &mut self.stack,
                    &mut self.dag_scratch,
                    cur_ty,
                    args_off + subst_start,
                    arg_idx - subst_start,
                )?;
                subst_start = arg_idx;
            }
            if *vm_depth >= MAX_VM_DEPTH {
                self.arena.reset(saved_scratch);
                return Err(ErrorKind::StackOverflow);
            }
            *vm_depth += 1;
            self.stack.push_arr(
                &mut self.arena,
                &[
                    e,
                    args_off,
                    args_len,
                    cur_ty,
                    arg_idx,
                    subst_start,
                    0,
                    1,
                    saved_scratch,
                    F_INFER_APP_SPINE,
                ],
            )?;
            return Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                e: cur_ty,
                unfold_delta: true,
            }));
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn infer_lam_tel_advance(
        &mut self,
        e: u32,
        orig_tys_off: u32,
        count: u32,
        idx: u32,
        inner_body: u32,
        fids_off: u32,
        fexprs_off: u32,
        saved_lctx: u32,
        saved_scratch: u32,
        vm_depth: &mut u32,
    ) -> Result<DispatchOut, ErrorKind> {
        let out = self.infer_lam_tel_advance_inner(
            e,
            orig_tys_off,
            count,
            idx,
            inner_body,
            fids_off,
            fexprs_off,
            saved_lctx,
            saved_scratch,
            vm_depth,
        );
        if out.is_err() {
            let _ = self.lctx.pop_to(&mut self.arena, saved_lctx);
            self.arena.reset(saved_scratch);
        }
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn infer_lam_tel_advance_inner(
        &mut self,
        e: u32,
        orig_tys_off: u32,
        count: u32,
        mut idx: u32,
        inner_body: u32,
        fids_off: u32,
        fexprs_off: u32,
        saved_lctx: u32,
        saved_scratch: u32,
        vm_depth: &mut u32,
    ) -> Result<DispatchOut, ErrorKind> {
        while idx < count {
            let orig_ty = self.arena.get(orig_tys_off + idx)?;
            let inst_ty = if idx == 0 {
                orig_ty
            } else {
                expr_ops::instantiate_many_rev(
                    &mut self.arena,
                    &mut self.exprs,
                    &mut self.stack,
                    &mut self.dag_scratch,
                    orig_ty,
                    fexprs_off,
                    idx,
                )?
            };
            if let Some(ty_ty) = self.try_infer_fast(inst_ty)? {
                if matches!(self.exprs.view(&self.arena, ty_ty)?, ExprView::Sort(_)) {
                    let (fid, fexpr) = self.lctx_fvar()?;
                    self.lctx.push(&mut self.arena, fid, inst_ty, SENTINEL)?;
                    self.arena.set(fids_off + idx, fid)?;
                    self.arena.set(fexprs_off + idx, fexpr)?;
                    idx += 1;
                    continue;
                }
                self.arena.set(fids_off + idx, inst_ty)?;
                *vm_depth += 1;
                self.stack.push_arr(
                    &mut self.arena,
                    &[
                        e,
                        orig_tys_off,
                        count,
                        idx,
                        inner_body,
                        fids_off,
                        fexprs_off,
                        (saved_lctx << 2) | 1,
                        saved_scratch,
                        F_INFER_LAM_TEL,
                    ],
                )?;
                return Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                    e: ty_ty,
                    unfold_delta: true,
                }));
            }
            self.arena.set(fids_off + idx, inst_ty)?;
            *vm_depth += 1;
            self.stack.push_arr(
                &mut self.arena,
                &[
                    e,
                    orig_tys_off,
                    count,
                    idx,
                    inner_body,
                    fids_off,
                    fexprs_off,
                    saved_lctx << 2,
                    saved_scratch,
                    F_INFER_LAM_TEL,
                ],
            )?;
            return Ok(DispatchOut::PushAndRun(VmTask::Infer(inst_ty)));
        }
        let body_inst = expr_ops::instantiate_many_rev(
            &mut self.arena,
            &mut self.exprs,
            &mut self.stack,
            &mut self.dag_scratch,
            inner_body,
            fexprs_off,
            count,
        )?;
        if let Some(w) = self.try_infer_fast(body_inst)? {
            return self.finish_lam_tel(
                e,
                orig_tys_off,
                fids_off,
                count,
                saved_lctx,
                saved_scratch,
                w,
            );
        }
        *vm_depth += 1;
        self.stack.push_arr(
            &mut self.arena,
            &[
                e,
                orig_tys_off,
                count,
                count,
                inner_body,
                fids_off,
                fexprs_off,
                (saved_lctx << 2) | 2,
                saved_scratch,
                F_INFER_LAM_TEL,
            ],
        )?;
        Ok(DispatchOut::PushAndRun(VmTask::Infer(body_inst)))
    }

    #[allow(clippy::too_many_arguments)]
    fn infer_forall_tel_advance(
        &mut self,
        e: u32,
        tys_off: u32,
        count: u32,
        idx: u32,
        inner_body: u32,
        lvls_off: u32,
        fexprs_off: u32,
        saved_lctx: u32,
        saved_scratch: u32,
        vm_depth: &mut u32,
    ) -> Result<DispatchOut, ErrorKind> {
        let out = self.infer_forall_tel_advance_inner(
            e,
            tys_off,
            count,
            idx,
            inner_body,
            lvls_off,
            fexprs_off,
            saved_lctx,
            saved_scratch,
            vm_depth,
        );
        if out.is_err() {
            let _ = self.lctx.pop_to(&mut self.arena, saved_lctx);
            self.arena.reset(saved_scratch);
        }
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn infer_forall_tel_advance_inner(
        &mut self,
        e: u32,
        tys_off: u32,
        count: u32,
        mut idx: u32,
        inner_body: u32,
        lvls_off: u32,
        fexprs_off: u32,
        saved_lctx: u32,
        saved_scratch: u32,
        vm_depth: &mut u32,
    ) -> Result<DispatchOut, ErrorKind> {
        while idx < count {
            let orig_ty = self.arena.get(tys_off + idx)?;
            let inst_ty = if idx == 0 {
                orig_ty
            } else {
                expr_ops::instantiate_many_rev(
                    &mut self.arena,
                    &mut self.exprs,
                    &mut self.stack,
                    &mut self.dag_scratch,
                    orig_ty,
                    fexprs_off,
                    idx,
                )?
            };
            if let Some(ty_ty) = self.try_infer_fast(inst_ty)? {
                if let ExprView::Sort(l_raw) = self.exprs.view(&self.arena, ty_ty)? {
                    let nl = level::normalize(
                        &mut self.arena,
                        &mut self.levels,
                        &mut self.stack,
                        l_raw,
                    )?;
                    self.arena.set(lvls_off + idx, nl)?;
                    let (fid, fexpr) = self.lctx_fvar()?;
                    self.lctx.push(&mut self.arena, fid, inst_ty, SENTINEL)?;
                    self.arena.set(fexprs_off + idx, fexpr)?;
                    idx += 1;
                    continue;
                }
                self.arena.set(lvls_off + idx, inst_ty)?;
                *vm_depth += 1;
                self.stack.push_arr(
                    &mut self.arena,
                    &[
                        e,
                        tys_off,
                        count,
                        idx,
                        inner_body,
                        lvls_off,
                        fexprs_off,
                        (saved_lctx << 2) | 1,
                        saved_scratch,
                        F_INFER_FORALL_TEL,
                    ],
                )?;
                return Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                    e: ty_ty,
                    unfold_delta: true,
                }));
            }
            self.arena.set(lvls_off + idx, inst_ty)?;
            *vm_depth += 1;
            self.stack.push_arr(
                &mut self.arena,
                &[
                    e,
                    tys_off,
                    count,
                    idx,
                    inner_body,
                    lvls_off,
                    fexprs_off,
                    saved_lctx << 2,
                    saved_scratch,
                    F_INFER_FORALL_TEL,
                ],
            )?;
            return Ok(DispatchOut::PushAndRun(VmTask::Infer(inst_ty)));
        }
        let body_inst = expr_ops::instantiate_many_rev(
            &mut self.arena,
            &mut self.exprs,
            &mut self.stack,
            &mut self.dag_scratch,
            inner_body,
            fexprs_off,
            count,
        )?;
        if let Some(b_ty) = self.try_infer_fast(body_inst)? {
            if let ExprView::Sort(lb_raw) = self.exprs.view(&self.arena, b_ty)? {
                self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                let mut acc = level::normalize(
                    &mut self.arena,
                    &mut self.levels,
                    &mut self.stack,
                    lb_raw,
                )?;
                let mut k = count;
                while k > 0 {
                    k -= 1;
                    let lk = self.arena.get(lvls_off + k)?;
                    acc = level::mk_norm_imax_inner(&mut self.arena, &mut self.levels, lk, acc)?;
                }
                let res = self.exprs.mk_sort(&mut self.arena, &self.levels, acc)?;
                self.arena.reset(saved_scratch);
                self.store_infer_cache(e, res)?;
                return Ok(DispatchOut::Return(VmVal::Word(res)));
            }
            *vm_depth += 1;
            self.stack.push_arr(
                &mut self.arena,
                &[
                    e,
                    tys_off,
                    count,
                    count,
                    inner_body,
                    lvls_off,
                    fexprs_off,
                    (saved_lctx << 2) | 3,
                    saved_scratch,
                    F_INFER_FORALL_TEL,
                ],
            )?;
            return Ok(DispatchOut::PushAndRun(VmTask::Whnf {
                e: b_ty,
                unfold_delta: true,
            }));
        }
        *vm_depth += 1;
        self.stack.push_arr(
            &mut self.arena,
            &[
                e,
                tys_off,
                count,
                count,
                inner_body,
                lvls_off,
                fexprs_off,
                (saved_lctx << 2) | 2,
                saved_scratch,
                F_INFER_FORALL_TEL,
            ],
        )?;
        Ok(DispatchOut::PushAndRun(VmTask::Infer(body_inst)))
    }

    #[allow(clippy::too_many_arguments)]
    fn defeq_start_binder_tel(
        &mut self,
        a_orig: u32,
        b_orig: u32,
        t: u32,
        s: u32,
        is_forall: bool,
        delta_steps: u32,
        saved_scratch: u32,
        vm_depth: &mut u32,
    ) -> Result<DispatchOut, ErrorKind> {
        let mut count = 0u32;
        let mut c1 = t;
        let mut c2 = s;
        loop {
            match (
                self.exprs.view(&self.arena, c1)?,
                self.exprs.view(&self.arena, c2)?,
            ) {
                (ExprView::Forall { body: b1, .. }, ExprView::Forall { body: b2, .. })
                    if is_forall =>
                {
                    count = count.checked_add(1).ok_or(ErrorKind::StackOverflow)?;
                    c1 = b1;
                    c2 = b2;
                }
                (ExprView::Lam { body: b1, .. }, ExprView::Lam { body: b2, .. }) if !is_forall => {
                    count = count.checked_add(1).ok_or(ErrorKind::StackOverflow)?;
                    c1 = b1;
                    c2 = b2;
                }
                _ => break,
            }
        }
        let body1 = c1;
        let body2 = c2;
        let tel_off = self.arena.alloc_scratch(5)?;
        let t1s_off = self.arena.alloc_scratch(count)?;
        let t2s_off = self.arena.alloc_scratch(count)?;
        let fexprs_off = self.arena.alloc_scratch(count)?;
        self.arena.set(tel_off, t1s_off)?;
        self.arena.set(tel_off + 1, t2s_off)?;
        self.arena.set(tel_off + 2, fexprs_off)?;
        self.arena.set(tel_off + 3, body1)?;
        self.arena.set(tel_off + 4, body2)?;
        c1 = t;
        c2 = s;
        let mut i = 0u32;
        while i < count {
            let (ty1, nb1) = match self.exprs.view(&self.arena, c1)? {
                ExprView::Forall { ty, body, .. } | ExprView::Lam { ty, body, .. } => (ty, body),
                _ => break,
            };
            let (ty2, nb2) = match self.exprs.view(&self.arena, c2)? {
                ExprView::Forall { ty, body, .. } | ExprView::Lam { ty, body, .. } => (ty, body),
                _ => break,
            };
            self.arena.set(t1s_off + i, ty1)?;
            self.arena.set(t2s_off + i, ty2)?;
            c1 = nb1;
            c2 = nb2;
            i += 1;
        }
        let saved_lctx = self.lctx.len();
        self.defeq_binder_tel_step(
            a_orig,
            b_orig,
            t,
            s,
            tel_off,
            count,
            0,
            saved_lctx,
            delta_steps,
            saved_scratch,
            vm_depth,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn defeq_binder_tel_step(
        &mut self,
        a_orig: u32,
        b_orig: u32,
        t: u32,
        s: u32,
        tel_off: u32,
        count: u32,
        mut idx: u32,
        saved_lctx: u32,
        delta_steps: u32,
        saved_scratch: u32,
        vm_depth: &mut u32,
    ) -> Result<DispatchOut, ErrorKind> {
        let t1s_off = self.arena.get(tel_off)?;
        let t2s_off = self.arena.get(tel_off + 1)?;
        let fexprs_off = self.arena.get(tel_off + 2)?;
        while idx < count {
            let raw1 = self.arena.get(t1s_off + idx)?;
            let raw2 = self.arena.get(t2s_off + idx)?;
            let it1 = if idx == 0 {
                raw1
            } else {
                expr_ops::instantiate_many_rev(
                    &mut self.arena,
                    &mut self.exprs,
                    &mut self.stack,
                &mut self.dag_scratch,
                    raw1,
                    fexprs_off,
                    idx,
                )?
            };
            let it2 = if raw1 == raw2 {
                it1
            } else if idx == 0 {
                raw2
            } else {
                expr_ops::instantiate_many_rev(
                    &mut self.arena,
                    &mut self.exprs,
                    &mut self.stack,
                &mut self.dag_scratch,
                    raw2,
                    fexprs_off,
                    idx,
                )?
            };
            if it1 == it2 {
                let (fid, fexpr) = self.lctx_fvar()?;
                self.lctx.push(&mut self.arena, fid, it1, SENTINEL)?;
                self.arena.set(fexprs_off + idx, fexpr)?;
                idx += 1;
                continue;
            }
            return self.push_defeq_and_run(
                a_orig,
                b_orig,
                t,
                s,
                DE_TEL_DOM | DE_FLAG_LCTX_PUSHED,
                delta_steps,
                saved_scratch,
                tel_off,
                count,
                idx,
                it1,
                saved_lctx,
                VmTask::DefEq { a: it1, b: it2 },
                vm_depth,
            );
        }
        let body1 = self.arena.get(tel_off + 3)?;
        let body2 = self.arena.get(tel_off + 4)?;
        let nb1 = expr_ops::instantiate_many_rev(
            &mut self.arena,
            &mut self.exprs,
            &mut self.stack,
                &mut self.dag_scratch,
            body1,
            fexprs_off,
            count,
        )?;
        let nb2 = expr_ops::instantiate_many_rev(
            &mut self.arena,
            &mut self.exprs,
            &mut self.stack,
                &mut self.dag_scratch,
            body2,
            fexprs_off,
            count,
        )?;
        self.push_defeq_and_run(
            a_orig,
            b_orig,
            t,
            s,
            DE_BINDER_BODY | DE_FLAG_LCTX_PUSHED,
            delta_steps,
            saved_scratch,
            0,
            0,
            0,
            0,
            saved_lctx,
            VmTask::DefEq { a: nb1, b: nb2 },
            vm_depth,
        )
    }
}

enum DispatchOut {
    PushAndRun(VmTask),
    Return(VmVal),
}

pub fn format_u32_dec(mut v: u32, out: &mut [u8]) -> usize {
    if v == 0 {
        if let Some(slot) = out.first_mut() {
            *slot = b'0';
            return 1;
        }
        return 0;
    }
    let mut tmp = [0u8; 10];
    let mut n = 0usize;
    while v > 0 && n < tmp.len() {
        if let Some(slot) = tmp.get_mut(n) {
            *slot = b'0' + (v % 10) as u8;
        }
        v /= 10;
        n += 1;
    }
    let mut i = 0usize;
    while i < n {
        let Some(dst) = out.get_mut(i) else {
            break;
        };
        *dst = tmp.get(n - 1 - i).copied().unwrap_or(b'0');
        i += 1;
    }
    i
}

pub fn format_prefixed_u64(prefix: &[u8], mut v: u64, out: &mut [u8]) -> usize {
    let mut pos = 0usize;
    while pos < prefix.len() && pos < out.len() {
        if let (Some(dst), Some(&src)) = (out.get_mut(pos), prefix.get(pos)) {
            *dst = src;
        }
        pos += 1;
    }
    if v == 0 {
        if let Some(dst) = out.get_mut(pos) {
            *dst = b'0';
            pos += 1;
        }
        return pos;
    }
    let mut tmp = [0u8; 20];
    let mut n = 0usize;
    while v > 0 && n < tmp.len() {
        if let Some(slot) = tmp.get_mut(n) {
            *slot = b'0' + (v % 10) as u8;
        }
        v /= 10;
        n += 1;
    }
    let mut i = 0usize;
    while i < n && pos < out.len() {
        if let Some(dst) = out.get_mut(pos) {
            *dst = tmp.get(n - 1 - i).copied().unwrap_or(b'0');
        }
        pos += 1;
        i += 1;
    }
    pos
}
