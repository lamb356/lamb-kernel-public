// Warm-up first checks the ordinary whole slice in v1 order. Build a
// separate state by checking only declarations outside the edit cone.
pub(super) fn independent(
    view: &IrView<'_>,
    scratch: &mut [u32],
    config: CheckConfig,
    deferred: &[bool],
) -> Result<(crate::vm::Image, usize), ErrorKind> {
    let mut ks = KernelState::new(
        scratch,
        config,
        view.n_names(),
        view.n_levels(),
        view.n_exprs(),
        view.n_decls(),
    )?;
    ks.load_ir_view(view)?;
    ks.perm_floor = ks.arena.pos();
    ks.exprs.freeze_perm(ks.perm_floor);
    for (d, &skip) in view.decls.iter().zip(deferred) {
        if !skip {
            ks.add_decl(view, d, &mut [])?;
        }
    }
    // Record only work done for this edit in the delta counters.
    for memo in [&mut ks.defeq_memo, &mut ks.whnf_memo, &mut ks.infer_memo] {
        memo.hits = 0;
        memo.misses = 0;
        memo.evictions = 0;
    }
    ks.exprs_visited = 0;
    let bytes = ks.arena.used() as usize * std::mem::size_of::<u32>();
    Ok((ks.image(), bytes))
}

// The modified view contains fresh imports, if any, and one changed
// declaration. All other deferred declarations are checked again from the
// original view in dependency order. The private state is discarded even
// on failure, so a repair can always start from the immutable base.
pub(super) fn replay(
    mut ks: KernelState<'_>,
    base: &IrView<'_>,
    delta: &IrView<'_>,
    deferred: &[usize],
    edit: usize,
) -> Result<CheckOutcome, ErrorKind> {
    let original = (ks.nmap_off, ks.lmap_off, ks.emap_off, ks.emap_len);
    ks.load_ir_view(delta)?;
    let changed = (ks.nmap_off, ks.lmap_off, ks.emap_off, ks.emap_len);
    // Pin both sets of maps and all their existing expression references
    // before any reclamation can occur while switching between views.
    ks.perm_floor = ks.arena.pos();
    let (&replacement, imports) = delta.decls.split_last().ok_or(ErrorKind::MalformedIr)?;
    for decl in imports {
        ks.add_decl(delta, decl, &mut [])?;
    }
    let mut checked = imports.len() as u32;
    for &i in deferred {
        let (maps, view, decl) = if i == edit {
            (changed, delta, &replacement)
        } else {
            (original, base, &base.decls[i])
        };
        (ks.nmap_off, ks.lmap_off, ks.emap_off, ks.emap_len) = maps;
        ks.add_decl(view, decl, &mut [])?;
        // A proof body is lazily interned. Pin it before this map is
        // inactive so a reclamation through the other map cannot dangle it.
        ks.perm_floor = ks.arena.pos();
        checked += 1;
    }
    Ok(ks.make_outcome(true, checked, None, None, None, ks.arena.cap()))
}
