use super::*;
use crate::plan::ARITY_SHIFT;
use crate::primitives::LevelView;

fn node(env: &mut SharedEnv, tag: u8, a: u32, b: u32) -> u32 {
    env.append(Node::new(tag, a, b, 0)).unwrap()
}

// Route the roots through the normal encoder, including its variable and level flags.
fn evaluate<const N: usize>(
    mut env: SharedEnv,
    roots: [u32; N],
    test: impl FnOnce(&mut Eval<'_>, [u32; N]),
) {
    env.entries.insert(0, Entry::default());
    let start = env.entries.len();
    env.entries.extend(roots.map(|ty| Entry {
        ty,
        ..Entry::default()
    }));
    env.live_variables();
    env.templates();
    env.encode();
    let mut buf = vec![0; UNIVERSE_WORDS];
    let mut e = Eval::new(&env, &mut buf).unwrap();
    e.start(1, true).unwrap();
    test(&mut e, std::array::from_fn(|i| env.entries[start + i].ty));
}

#[test]
fn deep_lookup_crosses_full_spans_and_unrelated_frames() {
    let mut env = SharedEnv::default();
    let x = node(&mut env, VAR, 0, 0);
    let y = node(&mut env, VAR, 1, 0);
    let first = node(&mut env, APP, x, x);
    let body = node(&mut env, APP, x, y);
    evaluate(env, [first, body], |e, [first, body]| {
        let mut ctx = e.enter(first, 0, Term::nat(0)).unwrap().ctx;
        for i in 1..600 {
            if i == 270 || i == 271 {
                // A sibling interrupts physical adjacency without extending our scope.
                e.enter(body, ctx, Term::nat(1000 + i)).unwrap();
            }
            ctx = e.enter(body, ctx, Term::nat(i)).unwrap().ctx;
        }
        for i in 0..600 {
            assert_eq!(e.close(i, ctx), Term::nat(599 - i), "index {i}");
        }
        assert_eq!(e.close(600, ctx), EMPTY);
    });
}

#[test]
fn beta_blocks_match_single_steps_in_application_order() {
    // Width, indices in application order, stored words (including a sparse mask).
    let cases: &[(usize, &[u32], usize)] = &[
        (4, &[3, 0], 4),           // too short to compress
        (5, &[2, 4, 0, 1], 5),     // a mask would cost the same as the hole
        (7, &[0, 3], 4),           // unused outer arguments
        (6, &[6], 1),              // all arguments erased, parent still reachable
        (6, &[5, 0, 6, 2], 4),     // index 6 comes from the parent
        (63, &[31, 62, 0, 33], 5), // both halves of the mask
    ];
    for &(k, indices, words) in cases {
        let mut env = SharedEnv::default();
        let ty = node(&mut env, SORT, 0, 0);
        let x = node(&mut env, VAR, 0, 0);
        let parent = node(&mut env, APP, x, x);
        let mut root = ty;
        for &i in indices {
            let v = node(&mut env, VAR, i, 0);
            root = node(&mut env, APP, root, v);
        }
        for _ in 0..k {
            root = node(&mut env, LAM, ty, root);
        }
        evaluate(env, [parent, root], |e, [parent, root]| {
            let outer = Term::nat(999);
            let ctx = e.enter(parent, 0, outer).unwrap().ctx;
            let mut single = e.close(root, ctx);
            let arg = |j: usize| Term::nat(j as u32 + 1);
            let (packed, used) = e
                .beta_block(single, k + 1, |j| {
                    assert!(
                        j < k && indices.contains(&((k - j - 1) as u32)),
                        "unused argument {j}"
                    );
                    arg(j)
                })
                .unwrap();
            assert_eq!(used, k);
            assert_eq!(e.blocks.len(), words, "width {k}");
            for j in 0..k {
                single = e.enter(e.node(single).b, single.ctx, arg(j)).unwrap();
            }
            assert!(e.same_closure(packed, single));
            let spine = e.spine(packed).unwrap();
            assert_eq!(spine.len(), indices.len());
            for (j, &i) in indices.iter().enumerate() {
                let expected = if i == k as u32 {
                    outer
                } else {
                    Term::nat(k as u32 - i)
                };
                assert_eq!(spine.arg(j), expected, "width {k}, index {i}");
            }
            for i in 0..k as u32 {
                if !indices.contains(&i) {
                    assert_eq!(e.close(i, packed.ctx), EMPTY, "width {k}, hole {i}");
                }
            }
        });
    }
}

#[test]
fn beta_stops_at_63_and_resolves_the_outermost_variable() {
    let mut env = SharedEnv::default();
    let ty = node(&mut env, SORT, 0, 0);
    let mut root = node(&mut env, VAR, 63, 0);
    for _ in 0..64 {
        root = node(&mut env, LAM, ty, root);
    }
    evaluate(env, [root], |e, [root]| {
        let (tail, k) = e
            .beta_block(e.close(root, 0), 64, |i| Term::nat(i as u32))
            .unwrap();
        assert_eq!((tail.kind(), k), (LAM, 63));
        assert_eq!(
            e.beta_block(tail, 1, |_| Term::nat(63)).unwrap(),
            (Term::nat(0), 1)
        );
        assert_eq!(
            e.bind_block(0, tail.ctx, 3, |i| Term::nat(i as u32))
                .unwrap(),
            Term::nat(2)
        );
        assert_eq!(
            e.bind_block(3, tail.ctx, 3, |_| unreachable!()).unwrap(),
            Term::nat(62)
        );
    });
}

#[test]
fn weakening_preserves_templates_but_never_captures_or_swaps_variables() {
    let mut env = SharedEnv::default();
    let [x, y, z] = [0, 1, 2].map(|i| node(&mut env, VAR, i, 0));
    let xy = node(&mut env, APP, x, y);
    let xz = node(&mut env, APP, x, z);
    let tight = node(&mut env, LAM, x, xy);
    let weak = node(&mut env, LAM, y, xz);
    let yx = node(&mut env, APP, y, x);
    let swapped = node(&mut env, LAM, x, yx);
    let bound = node(&mut env, LAM, x, x);
    let free = node(&mut env, LAM, x, y);
    evaluate(
        env,
        [tight, weak, swapped, bound, free],
        |e, [tight, weak, swapped, bound, free]| {
            let a = e.enter(tight, 0, Term::nat(10)).unwrap();
            let b = e.enter(weak, a.ctx, Term::nat(20)).unwrap();
            assert_ne!(a, b);
            assert!(e.same_closure(a, b));
            assert_eq!(e.canonical(a), a);
            assert_eq!(e.canonical(b), a);
            let other = e.enter(tight, 0, Term::nat(11)).unwrap();
            let c = e.enter(weak, other.ctx, Term::nat(20)).unwrap();
            assert!(!e.same_closure(a, c));
            assert!(!e.same_closure(a, e.close(swapped, a.ctx)));
            assert!(!e.same_closure(e.close(bound, a.ctx), e.close(free, a.ctx)));
        },
    );
}

#[test]
fn let_ids_are_private_and_do_not_advance_binder_depth() {
    evaluate(SharedEnv::default(), [], |e, []| {
        let ty = Term::sort(0);
        let scope = e.bound;
        let a = e.fresh(ty, Term::nat(7)).unwrap();
        let b = e.fresh(ty, Term::nat(7)).unwrap();
        let c = e.fresh(ty, Term::nat(8)).unwrap();
        assert_ne!(a, b);
        assert_ne!(b, c);
        assert_eq!(e.bound, scope);
        assert_eq!(e.whnf(a, true, 0).unwrap(), Term::nat(7));
        assert_eq!(e.whnf(c, true, 0).unwrap(), Term::nat(8));
        let x = e.fresh(ty, EMPTY).unwrap();
        assert_ne!(x, e.fresh(ty, EMPTY).unwrap());
        e.bound = scope;
        assert_eq!(e.fresh(ty, EMPTY).unwrap(), x);
        assert_eq!(e.local(x).val, EMPTY);
    });
}

// Two instances of C.{u} and the open expression λ (_ : Sort u), #1 #2.
fn with_levels(test: impl FnOnce(&mut Eval<'_>, [u32; 3])) {
    let mut env = SharedEnv::default();
    env.params.push(17);
    env.levels
        .extend([LevelView::Zero, LevelView::Succ(0), LevelView::Param(17)]);
    env.lists.extend([0, 1]);
    let ty = env
        .append(Node {
            flags: FLAG_LEVELS,
            ..Node::new(SORT, 2, 0, 0)
        })
        .unwrap();
    env.entries.push(Entry {
        flags: 1 << ARITY_SHIFT,
        ty,
        ..Entry::default()
    });
    let [zero, one] = [0, 1].map(|i| env.append(Node::new(CONST, 1, i, 1)).unwrap());
    let [x, y] = [1, 2].map(|i| node(&mut env, VAR, i, 0));
    let xy = node(&mut env, APP, x, y);
    let lam = node(&mut env, LAM, ty, xy);
    evaluate(env, [zero, one, lam], test);
}

#[test]
fn rewind_retires_temporary_keys_values_and_level_instances() {
    with_levels(|e, [zero, one, lam]| {
        let arg = |i: usize| Term::nat(10 + i as u32);
        let base = e.instance(e.close(zero, 0)).unwrap();
        let keep = e.bind_block(lam, base, 2, arg).unwrap();
        e.infer_memo.put(keep, false, keep.inferred_pi());
        let mark = e.mark();
        let c = e.close(one, 0);
        let instance = e.instance(c).unwrap();
        let temp = e.bind_block(lam, instance, 2, arg).unwrap();
        assert!(!e.same_closure(keep, temp));
        assert_eq!(e.level(2, temp.ctx).unwrap(), e.univ.raw(1));
        let scope = e.bound;
        let local = e.fresh(keep, EMPTY).unwrap();
        e.bound = scope;
        assert_eq!(e.canonical(temp), temp);
        e.infer_memo.put(temp, false, keep);
        e.whnf_memo.put(keep, false, local);
        e.eq_memo.put(keep, temp.inferred_pi(), true);
        e.checked.put(keep, false, temp);

        e.rewind(mark).unwrap();
        assert_eq!((e.blocks.len(), e.level_args.len()), (2, 1));
        assert_eq!(e.infer_memo.get(keep, false), Some(keep.inferred_pi()));
        assert_eq!(e.infer_memo.get(temp, false), None);
        assert_eq!(e.whnf_memo.get(keep, false), None);
        assert_eq!(e.eq_memo.get(keep, temp.inferred_pi()), None);
        assert_eq!(e.checked.get(keep, false), None);
        assert_eq!(e.canonical(keep), keep);
        assert_eq!(e.level(2, keep.ctx).unwrap(), e.univ.raw(0));
        assert_eq!(e.close(0, keep.ctx), arg(1));

        // Reuse both discarded indices for different kinds of objects.
        assert_eq!(e.fresh(keep, Term::nat(7)).unwrap(), local);
        assert_ne!(e.fresh(keep, EMPTY).unwrap(), local);
        assert_eq!(e.enter(lam, keep.ctx, arg(0)).unwrap().ctx, instance);
        let next = e.instance(c).unwrap();
        assert_ne!(next, instance);
        assert_eq!(e.level(2, next).unwrap(), e.univ.raw(1));
    });
}

#[test]
fn exact_block_and_level_limits_are_usable_and_rewindable() {
    with_levels(|e, [zero, one, lam]| {
        let mark = e.mark();
        e.blocks.resize(MAX_BLOCKS - 2, EMPTY);
        e.level_args.resize(MAX_LEVEL_ARGS - 1, e.univ.raw(0));
        let ctx = e.instance(e.close(one, 0)).unwrap();
        let last = e.bind_block(lam, ctx, 2, |i| Term::nat(i as u32)).unwrap();
        assert_eq!(e.close(1, last.ctx), Term::nat(0));
        assert_eq!(e.level(2, last.ctx).unwrap(), e.univ.raw(1));
        let frames = e.frames.len();
        assert_eq!(
            e.bind_block(lam, ctx, 2, |_| unreachable!()),
            Err(ErrorKind::ArenaOom)
        );
        assert_eq!(e.instance(e.close(zero, 0)), Err(ErrorKind::ArenaOom));
        assert_eq!(e.frames.len(), frames);
        assert_eq!(
            (e.blocks.len(), e.level_args.len()),
            (MAX_BLOCKS, MAX_LEVEL_ARGS)
        );
        e.rewind(mark).unwrap();
        assert_eq!((e.blocks.len(), e.level_args.len()), (0, 0));
        assert_eq!(e.peak, frames * 4 + MAX_BLOCKS * 2 + MAX_LEVEL_ARGS);
    });
}
