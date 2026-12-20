//! Validate the declarations that make literal typing and reduction meaningful.
//! Shared primitive declaration template grammar (matching Prelude.table).
//! Only primitive roots are required. A helper's shape matters precisely when
//! a matched primitive definition depends on that helper.

use lamb_kernel_core::ir::{DeclRef, DeclSafety, ExprRef, IrView, LevelRef, NameRef};

type Row = (u8, Vec<usize>);

#[derive(Default)]
struct Templates {
    names: Vec<(usize, u8, &'static str)>,
    nodes: Vec<Row>,
    digits: Vec<&'static str>,
    rules: Vec<Row>,
    guards: Vec<(usize, usize)>,
    standard: Vec<(usize, usize, bool)>,
}

fn templates() -> Templates {
    let mut t = Templates::default();
    t.names.push((0, 0, ""));
    t.nodes.push((0, vec![]));
    // Only trusted build-time data is parsed here. The runtime IR goes
    // through IrView, never this reader. All three index spaces start at 1.
    for line in include_str!("../../../lean/LambKernel/Kernel/Prelude.table").lines() {
        let tag = line.as_bytes()[0];
        let mut fields = line.split_ascii_whitespace().skip(1);
        let number = |s: &str| s.parse::<usize>().expect("invalid primitive template");
        match tag {
            b'n' => {
                let parent = number(fields.next().unwrap());
                let key = fields.next().unwrap();
                t.names.push((parent, key.as_bytes()[0], &key[1..]));
            }
            b'k' => {
                t.nodes.push((tag, vec![t.digits.len()]));
                t.digits.push(fields.next().unwrap());
            }
            b'R' => t.guards.push((
                number(fields.next().unwrap()),
                fields.next().map_or(0, number),
            )),
            b'V' => t.standard.push((
                number(fields.next().unwrap()),
                number(fields.next().unwrap()),
                fields.next() == Some("1"),
            )),
            b'I' | b'D' | b'A' | b'P' => t.rules.push((tag, fields.map(number).collect())),
            _ => t.nodes.push((tag, fields.map(number).collect())),
        }
    }
    t
}

// Zero is the sentinel for a name outside the trie. An unknown non-root
// prefix stays unknown, even when its last component is a primitive name.
fn symbols(view: &IrView<'_>, t: &Templates) -> Vec<usize> {
    let mut ids = Vec::with_capacity(view.n_names() as usize);
    for i in 0..view.n_names() {
        let lookup = |parent: u32, kind, seg: &str| {
            let id = ids[parent as usize];
            if parent != 0 && id == 0 {
                0
            } else {
                t.names.binary_search(&(id, kind, seg)).unwrap_or(0)
            }
        };
        let id = match view.name(i) {
            Some(NameRef::Str { parent, seg }) => lookup(parent, b's', seg),
            Some(NameRef::Num { parent, num }) => lookup(parent, b'n', &num.to_string()),
            _ => 0,
        };
        ids.push(id);
    }
    ids
}

// Include constructors and mutual items so neither can smuggle in the name
// of a primitive. A repeated binding cannot supply evidence for any rule.
fn bindings(view: &IrView<'_>, names: &[usize], count: usize) -> Vec<usize> {
    let mut bound = vec![0; count];
    for i in 0..view.n_decls() {
        let mut bind = |n: u32| {
            let id = names[n as usize];
            if id != 0 {
                bound[id] = if bound[id] == 0 {
                    i as usize + 1
                } else {
                    usize::MAX
                };
            }
        };
        match view.decl(i) {
            Some(
                DeclRef::Axiom { name, .. }
                | DeclRef::Def { name, .. }
                | DeclRef::Thm { name, .. }
                | DeclRef::Opaque { name, .. },
            ) => bind(name),
            Some(DeclRef::Induct {
                ind_type_start,
                ind_type_len,
                ..
            }) => {
                for j in ind_type_start..ind_type_start + ind_type_len {
                    if let Some(ty) = view.ind_type(j) {
                        bind(ty.name);
                        for k in ty.ctor_start..ty.ctor_start + ty.ctor_len {
                            if let Some(c) = view.ind_ctor(k) {
                                bind(c.name);
                            }
                        }
                    }
                }
            }
            Some(DeclRef::MutualDef {
                mut_def_start,
                mut_def_len,
            }) => {
                for j in mut_def_start..mut_def_start + mut_def_len {
                    if let Some(item) = view.mut_def(j) {
                        bind(item.name);
                    }
                }
            }
            Some(DeclRef::Quot) | None => (),
        }
    }
    bound
}

struct Matcher<'a, 'ir> {
    view: &'a IrView<'ir>,
    table: &'a Templates,
    names: &'a [usize],
    bound: &'a [usize],
    params: u32,
}

impl Matcher<'_, '_> {
    // Recursion always follows a strict subterm of the *template*. User
    // input cannot increase its depth or the number of nodes visited.
    fn level(&self, expected: usize, actual: u32) -> bool {
        let (tag, fields) = &self.table.nodes[expected];
        match (*tag, fields.as_slice(), self.view.level(actual)) {
            (b'z', [], Some(LevelRef::Zero)) => true,
            (b'p', &[p], Some(LevelRef::Param(n))) => self
                .view
                .name_list_at(self.params + p as u32)
                .is_some_and(|m| self.view.name_eq(n, m)),
            (b's', &[a], Some(LevelRef::Succ(x))) => self.level(a, x),
            (b'm', &[a, b], Some(LevelRef::Max(x, y)))
            | (b'i', &[a, b], Some(LevelRef::IMax(x, y))) => self.level(a, x) && self.level(b, y),
            _ => false,
        }
    }

    fn expr(&self, expected: usize, actual: u32) -> bool {
        let (tag, fields) = &self.table.nodes[expected];
        match (*tag, fields.as_slice(), self.view.expr(actual)) {
            (b'v', &[i], Some(ExprRef::BVar(j))) => i == j as usize,
            (b't', &[u], Some(ExprRef::Sort(l))) => self.level(u, l),
            (
                b'c',
                [id, ls @ ..],
                Some(ExprRef::Const {
                    name,
                    levels_start,
                    levels_len,
                }),
            ) => {
                self.names[name as usize] == *id
                    && ls.len() == levels_len as usize
                    && self
                        .view
                        .level_list_iter(levels_start, levels_len)
                        .zip(ls)
                        .all(|(l, &u)| self.level(u, l))
            }
            (
                b'a',
                &[a, b],
                Some(ExprRef::App {
                    fn_expr: x,
                    arg_expr: y,
                }),
            )
            | (b'l', &[a, b], Some(ExprRef::Lam { ty: x, body: y, .. }))
            | (b'f', &[a, b], Some(ExprRef::Forall { ty: x, body: y, .. })) => {
                self.expr(a, x) && self.expr(b, y)
            }
            (
                b'e',
                &[nd, a, b, c],
                Some(ExprRef::Let {
                    non_dep,
                    ty,
                    val,
                    body,
                    ..
                }),
            ) => {
                nd == non_dep as usize
                    && self.expr(a, ty)
                    && self.expr(b, val)
                    && self.expr(c, body)
            }
            (b'k', &[i], Some(ExprRef::LitNat(digits))) => self.table.digits[i] == digits,
            (
                b'j',
                &[id, field, s],
                Some(ExprRef::Proj {
                    type_name,
                    field_idx,
                    struct_expr,
                }),
            ) => {
                self.names[type_name as usize] == id
                    && field_idx as usize == field
                    && self.expr(s, struct_expr)
            }
            _ => false,
        }
    }

    fn matches(&mut self, tag: u8, fields: &[usize], index: usize, seen: &[usize]) -> bool {
        let &[id, arity, ty, ref tail @ ..] = fields else {
            return false;
        };
        let Some(decl) = self.view.decl((index - 1) as u32) else {
            return false;
        };
        let (start, len, typ) = match decl {
            DeclRef::Axiom {
                lparams_start: s,
                lparams_len: l,
                ty,
                is_unsafe: false,
                ..
            } if matches!(tag, b'A' | b'P') => (s, l, ty),
            DeclRef::Thm {
                lparams_start: s,
                lparams_len: l,
                ty,
                ..
            } if tag == b'P' => (s, l, ty),
            DeclRef::Def {
                lparams_start: s,
                lparams_len: l,
                ty,
                safety: DeclSafety::Safe,
                ..
            } if tag == b'D' => (s, l, ty),
            DeclRef::Induct {
                lparams_start: s,
                lparams_len: l,
                ind_type_start,
                ind_type_len: 1,
                is_unsafe: false,
                ..
            } if tag == b'I' => {
                let Some(t) = self.view.ind_type(ind_type_start) else {
                    return false;
                };
                if self.names[t.name as usize] != id {
                    return false;
                }
                (s, l, t.ty)
            }
            _ => return false,
        };
        if arity != len as usize {
            return false;
        }
        self.params = start;
        let deps = match tag {
            b'I' => &tail[3 + 2 * tail[2]..],
            b'D' => &tail[1..],
            _ => tail,
        };
        if !deps.iter().all(|&d| seen[d] != 0 && seen[d] < index) || !self.expr(ty, typ) {
            return false;
        }
        match decl {
            DeclRef::Def { val, .. } => self.expr(tail[0], val),
            DeclRef::Induct {
                num_params,
                ind_type_start,
                ..
            } => {
                let Some(t) = self.view.ind_type(ind_type_start) else {
                    return false;
                };
                num_params as usize == tail[0]
                    && self.bound[tail[1]] == 0
                    && t.ctor_len as usize == tail[2]
                    && (0..t.ctor_len).all(|i| {
                        let name = tail[3 + 2 * i as usize];
                        let ty = tail[4 + 2 * i as usize];
                        self.view.ind_ctor(t.ctor_start + i).is_some_and(|c| {
                            self.names[c.name as usize] == name
                                && self.bound[name] == index
                                && self.expr(ty, c.ty)
                        })
                    })
            }
            _ => true,
        }
    }
}

fn valid_with(view: &IrView<'_>, t: &Templates) -> bool {
    let names = symbols(view, t);
    let bound = bindings(view, &names, t.names.len());
    let mut matcher = Matcher {
        view,
        table: t,
        names: &names,
        bound: &bound,
        params: 0,
    };
    let mut seen = vec![0];
    let mut good = vec![false; t.names.len()];
    for (tag, fields) in &t.rules {
        let id = fields[0];
        let index = bound[id];
        if index != 0
            && index <= view.n_decls() as usize
            && matcher.matches(*tag, fields, index, &seen)
        {
            good[id] = true;
            if *tag == b'I' {
                for i in 0..fields[5] {
                    good[fields[6 + 2 * i]] = true;
                }
            }
            seen.push(index);
        } else {
            seen.push(0);
        }
    }
    // The names in Lean's standard-axiom allowlist have exact signatures.
    // Quotient constants additionally require a prior primitive declaration.
    for &(id, rule, need_quot) in &t.standard {
        let index = bound[id];
        if index == 0 {
            continue;
        }
        if index > view.n_decls() as usize {
            return false;
        }
        let pos = (index - 1) as u32;
        if matches!(
            view.decl(pos),
            Some(DeclRef::Axiom {
                is_unsafe: false,
                ..
            })
        ) && (seen[rule] != index
            || (need_quot && !(0..pos).any(|i| matches!(view.decl(i), Some(DeclRef::Quot)))))
        {
            return false;
        }
    }
    t.guards
        .iter()
        .all(|&(id, cond)| bound[id] == 0 || good[id] || (cond != 0 && bound[cond] == 0))
}

/// Call after wire validation, before loading any declaration into the VM.
pub(super) fn valid_prelude(view: &IrView<'_>) -> bool {
    // Workers share no cache or mutable state. Only the immutable template
    // survives between calls in one worker. Bindings are always rebuilt.
    thread_local! { static TABLE: Templates = templates(); }
    if !(1..view.n_names()).any(|i| {
        matches!(
            view.name(i),
            Some(NameRef::Str {
                parent: 0,
                seg: "Nat" | "Bool" | "String" | "propext" | "Classical" | "Quot"
            })
        )
    }) {
        return true;
    }
    TABLE.with(|t| valid_with(view, t))
}
