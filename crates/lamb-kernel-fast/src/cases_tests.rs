use super::*;
use crate::plan::{Entry, NON_SAFE};

const IND: u32 = 1;
const REC: u32 = 2;
const NIL: u32 = 3;
const CONS: u32 = 4;
const CASES: u32 = 5;

// Unpacked nodes, as seen by compile_cases. Node zero is the binder domain.
fn syntax<const N: usize>() -> (SharedEnv, [u32; N]) {
    let mut env = SharedEnv::default();
    env.append(Node::new(SORT, 0, 0, 0)).unwrap();
    let vars = std::array::from_fn(|i| env.append(Node::new(VAR, i as u32, 0, 0)).unwrap());
    (env, vars)
}

fn apply(env: &mut SharedEnv, head: u32, args: &[u32]) -> u32 {
    args.iter()
        .fold(head, |f, &a| env.append(Node::new(APP, f, a, 0)).unwrap())
}

fn bind(env: &mut SharedEnv, count: u32, body: u32) -> u32 {
    (0..count).fold(body, |b, _| env.append(Node::new(LAM, 0, b, 0)).unwrap())
}

fn binary_rule(env: &mut SharedEnv, head: u32, args: [u32; 2]) -> (Rule, u32) {
    let body = apply(env, head, &args);
    let rule = Rule {
        ctor: CONS,
        fields: 2,
        rhs: bind(env, 3, body),
        body: SENTINEL,
    };
    (rule, body)
}

#[test]
fn forwarding_preserves_field_order_after_substitution() {
    let (mut env, [y, x, f]) = syntax::<3>();
    // The sole prefix argument selects the last of three wrapper arguments.
    // Compare f x y directly, through (λ a => f a), and through (λ a b => f b a).
    let partial = apply(&mut env, x, &[y]);
    let swap = apply(&mut env, f, &[y, x]);
    let selections = [
        (y, SENTINEL, [x, y]),
        (bind(&mut env, 1, partial), partial, [x, y]),
        (bind(&mut env, 2, swap), swap, [y, x]),
    ];
    // Include duplicates, a prefix variable and a non-variable in either position.
    for a in [x, y, f, 0] {
        for b in [x, y, f, 0] {
            let (rule, body) = binary_rule(&mut env, f, [a, b]);
            for (selected, tail, expected) in selections {
                let branch = env.forwarded(&rule, 3, &[selected]);
                assert_eq!(
                    branch.map(|r| (r.ctor, r.minor, r.body, r.tail)),
                    ([a, b] == expected).then_some((CONS, 2, body, tail)),
                    "selection {selected}, arguments {a}, {b}"
                );
            }
        }
    }
}

#[test]
fn rule_and_minor_heads_must_select_in_scope_arguments() {
    let (mut env, [y, x, f, free]) = syntax::<4>();
    // The constant has the same payload as #2, the only valid rule head.
    let constant = env.append(Node::new(CONST, REC, 0, 0)).unwrap();
    for (head, minor) in [(x, y), (free, y), (constant, y), (f, free), (f, constant)] {
        let (rule, _) = binary_rule(&mut env, head, [x, y]);
        assert!(
            env.forwarded(&rule, 3, &[minor]).is_none(),
            "head {head}, minor {minor}"
        );
    }
}

struct Roots {
    body: u32,
    nil: u32,
    cons: u32,
    tail: u32,
    vars: [u32; 6],
}

fn list_cases() -> (SharedEnv, Roots) {
    let (mut env, v) = syntax::<6>();
    let rec = env.append(Node::new(CONST, REC, 0, 0)).unwrap();

    // Rule binders are A, motive, nil, cons, followed by the fields h, t.
    // The cons rule supplies a recursive hypothesis as its third argument.
    let nil = v[1];
    let ih = apply(&mut env, rec, &[v[5], v[4], v[3], v[2], v[0]]);
    let cons = apply(&mut env, v[2], &[v[1], v[0], ih]);
    let mut rule = |ctor, fields, body| Rule {
        ctor,
        fields,
        rhs: bind(&mut env, 4 + fields, body),
        body: SENTINEL,
    };
    let rules = vec![rule(NIL, 0, nil), rule(CONS, 2, cons)];

    // λ A xs motive step base => rec A motive base (λ h t ih => step h t) xs
    let tail = apply(&mut env, v[4], &[v[2], v[1]]);
    let step = bind(&mut env, 3, tail);
    let body = apply(&mut env, rec, &[v[4], v[2], v[0], step, v[3]]);
    let wrapper = bind(&mut env, 5, body);
    let entry = |flags, value| Entry {
        flags,
        value,
        ..Entry::default()
    };
    env.entries = vec![
        Entry::default(),
        entry(CONST_INDUCT, 0),
        entry(CONST_REC, 0),
        entry(CONST_CTOR, 0),
        entry(CONST_CTOR, 1),
        Entry {
            row: 1,
            ..entry(CONST_DEF, wrapper)
        },
    ];
    env.ind.push(Inductive {
        positive_sort: true,
        params: 1,
        ..Inductive::default()
    });
    env.ctor = [0, 2]
        .map(|fields| Constructor {
            ind: IND,
            fields,
            params: 1,
        })
        .into();
    env.rec.push(Recursor {
        ind: IND,
        prefix: 4,
        major: 4,
        rules,
        k_type: SENTINEL,
    });
    (
        env,
        Roots {
            body,
            nil,
            cons,
            tail,
            vars: v,
        },
    )
}

#[test]
fn compiles_both_branches_in_wrapper_argument_order() {
    let (mut env, roots) = list_cases();
    env.compile_cases();
    assert_eq!(env.entry(CASES).cases, 1);
    assert_eq!(env.cases.len(), 1);
    let plan = &env.cases[0];
    assert_eq!(
        (plan.ind, plan.width, plan.major, plan.body),
        (IND, 5, 1, roots.body)
    );
    let [nil, cons] = &*plan.branches else {
        panic!("expected both branches")
    };
    assert_eq!(
        (nil.ctor, nil.minor, nil.body, nil.tail),
        (NIL, 4, roots.nil, SENTINEL)
    );
    assert_eq!(
        (cons.ctor, cons.minor, cons.body, cons.tail),
        (CONS, 3, roots.cons, roots.tail)
    );
}

#[track_caller]
fn rejects(change: impl FnOnce(&mut SharedEnv, Roots)) {
    let (mut env, roots) = list_cases();
    change(&mut env, roots);
    env.compile_cases();
    assert_eq!(env.entry(CASES).cases, 0);
    assert!(env.cases.is_empty());
}

#[test]
fn rejects_recursive_results_and_captured_or_missing_fields() {
    // Keeping the hypothesis instead of t preserves arity but changes the result.
    rejects(|e, r| e.nodes[r.tail as usize].node.b = r.vars[0]);
    // A direct step would receive h, t and the recursive call.
    rejects(|e, r| {
        let step_app = e.node(r.body).a;
        e.nodes[step_app as usize].node.b = r.vars[1];
    });
    // The result head must come from outside the forwarding lambda.
    rejects(|e, r| {
        let step_h = e.node(r.tail).a;
        e.nodes[step_h as usize].node.a = r.vars[2];
    });
    rejects(|e, r| e.nodes[r.tail as usize].node.b = r.vars[3]);
    rejects(|e, r| e.nodes[r.tail as usize].node.b = r.vars[2]);
    rejects(|e, r| e.rec[0].rules[1].rhs = r.cons);
}

#[test]
fn rejects_unsuitable_recursors_and_inconsistent_constructor_metadata() {
    // Give the indexed recursor its extra argument so the spine is still saturated.
    rejects(|e, r| {
        e.rec[0].major += 1;
        let body = apply(e, r.body, &[r.vars[3]]);
        e.entries[CASES as usize].value = bind(e, 5, body);
    });
    rejects(|e, _| e.rec[0].k_type = 0);
    rejects(|e, _| e.rec[0].rules.clear());
    rejects(|e, _| e.ind[0].positive_sort = false);
    rejects(|e, _| e.ctor[1].ind = 0);
    rejects(|e, _| e.ctor[1].fields = 1);
    rejects(|e, _| e.rec[0].rules[1].ctor = REC);
}

#[test]
fn rejects_unsafe_declarations_and_malformed_wrappers() {
    rejects(|e, _| e.entries[CASES as usize].flags |= NON_SAFE);
    rejects(|e, _| e.entries[REC as usize].flags |= NON_SAFE);
    rejects(|e, _| e.entries[REC as usize].row = 1);
    rejects(|e, _| e.entries[CASES as usize].value = SENTINEL);
    rejects(|e, r| e.entries[CASES as usize].value = r.body);
    rejects(|e, r| e.nodes[r.body as usize].node.b = 0);
    rejects(|e, r| e.nodes[r.body as usize].node.b = r.vars[5]);
    rejects(|e, r| {
        let short = e.node(r.body).a;
        e.entries[CASES as usize].value = bind(e, 5, short);
    });
    rejects(|e, r| {
        let extra = apply(e, r.body, &[r.vars[0]]);
        e.entries[CASES as usize].value = bind(e, 5, extra);
    });
}
