// A snapshot is only made after checking the immutable subset. It never
// contains any previous version of a replayed declaration. This matters
// because the scalar checker embeds inferred types in expression nodes as
// well as keeping epoch-keyed memos. All reuse is monotone extension.
pub(crate) type Image =
    Box<dyn for<'a> Fn(&'a mut [u32]) -> Result<KernelState<'a>, ErrorKind> + Send>;

impl KernelState<'_> {
    pub(crate) fn image(self) -> Image {
        // Explicit destructuring makes any change to the upstream state's
        // layout a compile error until the new fields have been reviewed.
        macro_rules! freeze {
            ($($field:ident),+ $(,)?) => {{
                let KernelState { arena, $($field),+ } = self;
                let len = arena.words().len();
                let head = arena.words()[..arena.pos() as usize].to_vec();
                let tail = arena.words()[arena.top() as usize..].to_vec();
                Box::new(move |storage| {
                    if storage.len() != len { return Err(ErrorKind::ArenaOom); }
                    let mut arena = BumpArena::new(storage);
                    arena.alloc_perm_slice(&head)?;
                    arena.alloc_scratch_slice(&tail)?;
                    Ok(KernelState { arena, $($field),+ })
                })
            }}
        }
        freeze!(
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
            requested_memo_pow2,
            unfold_cache_off,
            unfold_cache_mask,
            cached_nat_const,
            cached_str_const,
            env_epoch,
            base_epoch,
            in_placeholder,
            placeholder_nonce,
            perm_floor,
            nmap_off,
            lmap_off,
            emap_off,
            emap_len,
            quot_initialized,
            any_unsafe_declared,
            any_partial_declared,
            next_fvar,
            exprs_visited,
            has_sorry_ax,
            used_axioms_count,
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
        )
    }
}
