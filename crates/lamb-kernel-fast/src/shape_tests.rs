use super::*;
use crate::env::*;

fn add(env: &mut SharedEnv, tag: u8, a: u32, b: u32) -> u32 {
    env.append(Node::new(tag, a, b, 0)).unwrap()
}

// Prefix notation expands every occurrence, even when two paths in the DAG
// reach the same variable at different binder depths.
#[derive(Debug, PartialEq, Eq)]
enum Symbol {
    Bound(u32),
    Free(u32),
    Op(u8),
    Proj(u32, u32),
    Sort(u32),
}

fn expand(env: &SharedEnv, id: u32, depth: u32, out: &mut Vec<Symbol>, slots: &mut Vec<u32>) {
    let n = env.nodes[id as usize].node;
    match n.tag {
        VAR if n.a < depth => out.push(Symbol::Bound(n.a)),
        VAR => {
            let index = n.a - depth;
            out.push(Symbol::Free(index));
            // A saturated leaf conservatively retains every lower slot.
            // Account for the binders on this path before merging paths.
            if n.a >= 63 {
                slots.extend(0..=index);
            } else {
                slots.push(index);
            }
        }
        SORT => out.push(Symbol::Sort(n.a)),
        PROJ => {
            out.push(Symbol::Proj(n.a, n.b));
            expand(env, n.c, depth, out, slots);
        }
        APP | LAM | PI | LET => {
            out.push(Symbol::Op(n.tag));
            expand(env, n.a, depth, out, slots);
            let bind = u32::from(matches!(n.tag, LAM | PI));
            expand(env, n.b, depth + bind, out, slots);
            if n.tag == LET {
                expand(env, n.c, depth + 1, out, slots);
            }
        }
        _ => panic!("unexpected test node {n:?}"),
    }
}

fn check(env: &mut SharedEnv) {
    env.live_variables();
    env.templates();
    assert!(env.nodes.iter().all(|m| m.meta.shape < env.nodes.len() as u32));
    let mut forms = Vec::new();
    for (i, nm) in env.nodes.iter().enumerate() {
        let (n, m) = (nm.node, nm.meta);
        let (mut term, mut slots) = (Vec::new(), Vec::new());
        expand(env, i as u32, 0, &mut term, &mut slots);
        slots.sort_unstable();
        slots.dedup();
        let width = slots.last().map_or(0, |&j| j + 1);
        assert_eq!(u32::from(n.loose), width, "node {i}");
        let rep = m.shape as usize;
        if width >= 64 {
            assert_eq!(m.free, u64::MAX, "node {i}");
            assert_eq!(rep, i, "saturated node {i}");
        } else {
            let mask = slots.iter().fold(0u64, |mk, &j| mk | (1 << j));
            assert_eq!(m.free, mask, "node {i}");
        }
        for symbol in &mut term {
            if let Symbol::Free(j) = symbol {
                *j = slots.binary_search(j).unwrap() as u32;
            }
        }
        forms.push((slots.len(), term));
        assert!(rep <= i, "forward representative {i} -> {rep}");
        assert_eq!(env.nodes[rep].meta.shape as usize, rep);
        assert_eq!(forms[i], forms[rep], "unsound alias {i} -> {rep}");
    }
}

#[test]
fn ordered_support_matches_expansion_for_small_open_terms() {
    let mut env = SharedEnv::default();
    let vars = [0, 1, 2, 32, 62].map(|j| add(&mut env, VAR, j, 0));
    // All overlaps and permutations of three occurrences, on both sides
    // of the root. Repeated variables also exercise the singleton case.
    for x in vars {
        for y in vars {
            let pair = add(&mut env, APP, x, y);
            for tag in [APP, LAM, PI] {
                for z in vars {
                    add(&mut env, tag, z, pair);
                    add(&mut env, tag, pair, z);
                }
            }
        }
    }
    check(&mut env);
    for tag in [VAR, APP, LAM, PI] {
        let shared = env
            .nodes
            .iter()
            .any(|nm| nm.node.tag == tag && nm.meta.free != env.nodes[nm.meta.shape as usize].meta.free);
        assert!(shared, "no sharing across distinct supports for tag {tag}");
    }
}

#[test]
fn nested_binders_distinguish_capture_from_weakening() {
    let mut env = SharedEnv::default();
    let [x, y, z, a, b, c] = [0, 1, 2, 32, 33, 34].map(|j| add(&mut env, VAR, j, 0));
    let [xz, xc, xy] = [z, c, y].map(|arg| add(&mut env, APP, x, arg));
    let [tight, weak, captured] =
        [(y, xz), (b, xc), (y, xy)].map(|(ty, body)| add(&mut env, LAM, ty, body));
    let [p, q, r] =
        [(x, tight), (a, weak), (x, captured)].map(|(ty, body)| add(&mut env, PI, ty, body));
    check(&mut env);
    assert_eq!(env.nodes[p as usize].meta.shape, env.nodes[q as usize].meta.shape);
    assert_ne!(env.nodes[p as usize].meta.shape, env.nodes[r as usize].meta.shape);
}

#[test]
fn let_and_projection_payloads_survive_sharing_in_parents() {
    let mut env = SharedEnv::default();
    let [x, y, z, w, a, b] = [0, 2, 7, 12, 31, 62].map(|j| add(&mut env, VAR, j, 0));
    let [xy, xz] = [y, z].map(|arg| add(&mut env, APP, x, arg));
    // The first two lets use the same ordered slots at [1,2,7] and [6,7,12].
    let [l, weak, swapped] = [(z, y, xy), (w, z, xz), (y, z, xy)]
        .map(|(ty, val, body)| env.append(Node::new(LET, ty, val, body)).unwrap());
    let projections = [
        (8, 0, l),
        (8, 0, weak),
        (8, 1, l),
        (9, 0, l),
        (8, 0, swapped),
    ]
    .map(|(ty, field, s)| env.append(Node::new(PROJ, ty, field, s)).unwrap());
    let mut pairs = Vec::new();
    for head in [l, weak, swapped].into_iter().chain(projections) {
        let pair = [a, b].map(|arg| add(&mut env, APP, head, arg));
        pairs.push(pair);
        add(&mut env, APP, head, x); // Same arity, extra slot precedes the head's slots.
    }
    check(&mut env);
    for [p, q] in pairs {
        assert_eq!(env.nodes[p as usize].meta.shape, env.nodes[q as usize].meta.shape);
    }
}

#[test]
fn colliding_keys_with_identical_masks_remain_distinct() {
    let mut env = SharedEnv::default();
    let [x, y, z] = [0, 1, 2].map(|j| add(&mut env, VAR, j, 0));
    let p = env.append(Node::new(PROJ, 1, 0, x)).unwrap();
    let q = env.append(Node::new(PROJ, 1, 1, x)).unwrap();
    let l = env.append(Node::new(LET, x, x, y)).unwrap();
    // In the 32-slot table APP(0,0) and APP(3,5) collide because
    // 3 * 17 and 5 * 23 have identical low five bits.
    let first = add(&mut env, APP, x, x);
    let other = add(&mut env, APP, p, l);
    add(&mut env, APP, q, l);
    let [retry, weak] = [y, z].map(|v| add(&mut env, APP, v, v));
    check(&mut env);
    assert_ne!(env.nodes[first as usize].meta.shape, env.nodes[other as usize].meta.shape);
    assert_eq!(env.nodes[retry as usize].meta.shape, env.nodes[weak as usize].meta.shape);
}

#[test]
fn saturation_survives_shifts_and_preserves_slot_positions() {
    let mut env = SharedEnv::default();
    let ty = add(&mut env, SORT, 0, 0);
    let [x, y, top, full, beyond] = [0, 1, 62, 63, 64].map(|j| add(&mut env, VAR, j, 0));
    for v in [top, full, beyond] {
        add(&mut env, APP, v, v);
    }
    let inner = add(&mut env, PI, ty, beyond);
    let outer = add(&mut env, LAM, ty, inner);
    let shifted = add(&mut env, LAM, ty, full);
    let local = env.append(Node::new(LET, ty, ty, full)).unwrap();
    let proj = env.append(Node::new(PROJ, 1, 0, local)).unwrap();
    // The exact supports of lo and mid differ by weakening. Their stored
    // masks are both dense, so the two arguments select different slots.
    let [lo, mid, hi] = [x, y, top].map(|v| add(&mut env, APP, shifted, v));
    check(&mut env);
    assert_eq!(env.nodes[top as usize].meta.free, 1 << 62);
    assert_eq!(env.nodes[inner as usize].meta.free, u64::MAX);
    for id in [outer, shifted, local, proj, lo, mid, hi] {
        assert_eq!(env.nodes[id as usize].meta.free, u64::MAX >> 1);
    }
    assert_ne!(env.nodes[lo as usize].meta.shape, env.nodes[mid as usize].meta.shape);
    assert_ne!(env.nodes[lo as usize].meta.shape, env.nodes[hi as usize].meta.shape);
}
