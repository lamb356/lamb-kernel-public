//! Compile the exact v1 declaration rules in a private module and bake
//! `lean/LambKernel/Kernel/Prelude.table` into static Rust arrays so
//! `valid_prelude` incurs zero runtime parsing or TLS initialization.
use std::{env, fmt::Write as _, fs, path::PathBuf};

fn emit_prelude(table_src: &str) -> String {
    let mut names: Vec<(u16, u8, &str)> = vec![(0, 0, "")];
    let mut digits: Vec<&str> = Vec::new();
    let mut node_args: Vec<u16> = Vec::new();
    let mut nodes: Vec<(u8, u16, u8)> = vec![(0, 0, 0)];
    let mut rule_args: Vec<u16> = Vec::new();
    let mut rules: Vec<(u8, u16, u8)> = Vec::new();
    let mut guards: Vec<(u16, u16)> = Vec::new();
    let mut standard: Vec<(u16, u16, bool)> = Vec::new();

    for line in table_src.lines() {
        if line.is_empty() {
            continue;
        }
        let tag = line.as_bytes()[0];
        let mut fields = line.split_ascii_whitespace().skip(1);
        let num = |s: &str| s.parse::<u16>().expect("invalid primitive template u16");
        match tag {
            b'n' => {
                let parent = num(fields.next().expect("missing name parent"));
                let key = fields.next().expect("missing name key");
                assert!(!key.is_empty(), "empty name key");
                names.push((parent, key.as_bytes()[0], &key[1..]));
            }
            b'k' => {
                let d_idx = u16::try_from(digits.len()).expect("digits overflow u16");
                let start = u16::try_from(node_args.len()).expect("node_args overflow u16");
                node_args.push(d_idx);
                nodes.push((tag, start, 1));
                digits.push(fields.next().expect("missing k digits"));
            }
            b'R' => {
                let id = num(fields.next().expect("missing R id"));
                let cond = fields.next().map_or(0, num);
                guards.push((id, cond));
            }
            b'V' => {
                let id = num(fields.next().expect("missing V id"));
                let rule = num(fields.next().expect("missing V rule"));
                let need_quot = fields.next() == Some("1");
                standard.push((id, rule, need_quot));
            }
            b'I' | b'D' | b'A' | b'P' => {
                let start = u16::try_from(rule_args.len()).expect("rule_args overflow u16");
                let mut len = 0u8;
                for f in fields {
                    rule_args.push(num(f));
                    len = len.checked_add(1).expect("rule arity overflow u8");
                }
                rules.push((tag, start, len));
            }
            b'z' | b'p' | b's' | b'm' | b'i' | b'v' | b't' | b'c' | b'a' | b'l' | b'f' | b'e'
            | b'j' => {
                let start = u16::try_from(node_args.len()).expect("node_args overflow u16");
                let mut len = 0u8;
                for f in fields {
                    node_args.push(num(f));
                    len = len.checked_add(1).expect("node arity overflow u8");
                }
                nodes.push((tag, start, len));
            }
            other => panic!("unexpected Prelude.table tag: {:?}", other as char),
        }
    }

    assert!(names.len() <= u16::MAX as usize, "names overflow u16");
    assert!(
        names.windows(2).all(|w| w[0] < w[1]),
        "Prelude.table names must be strictly sorted"
    );

    // Precompute contiguous child ranges [start, end) in NAMES for each parent id.
    // Index 0 is the dummy sentinel (0, 0, ""), skipped so range 0 holds only real roots.
    let mut name_ranges = vec![(0u16, 0u16); names.len()];
    let mut i = 1usize;
    while i < names.len() {
        let parent = names[i].0 as usize;
        assert!(parent < names.len(), "name parent out of range");
        let start = i;
        while i < names.len() && names[i].0 as usize == parent {
            i += 1;
        }
        name_ranges[parent] = (start as u16, i as u16);
    }

    let mut out = String::with_capacity(128 * 1024);
    out.push_str(
        "mod prelude {\n\
         use crate::ir::{DeclRef, DeclSafety, ExprRef, LevelRef, NameRef};\n\
         use crate::Input as IrView;\n\n",
    );
    let _ = writeln!(out, "const N_NAMES: usize = {};", names.len());
    let _ = writeln!(out, "const N_RULES: usize = {};", rules.len());

    out.push_str("static NAMES: &[(u16, u8, &str)] = &[\n");
    for (p, k, s) in &names {
        let _ = writeln!(out, "    ({p}, {k}, {s:?}),");
    }
    out.push_str("];\n");

    out.push_str("static NAME_RANGES: &[(u16, u16)] = &[\n");
    for (s, e) in &name_ranges {
        let _ = writeln!(out, "    ({s}, {e}),");
    }
    out.push_str("];\n");

    out.push_str("static DIGITS: &[&str] = &[\n");
    for d in &digits {
        let _ = writeln!(out, "    {d:?},");
    }
    out.push_str("];\n");

    out.push_str("static NODE_ARGS: &[u16] = &[\n");
    for chunk in node_args.chunks(16) {
        out.push_str("    ");
        for v in chunk {
            let _ = write!(out, "{v}, ");
        }
        out.push('\n');
    }
    out.push_str("];\n");

    out.push_str("static NODES: &[(u8, u16, u8)] = &[\n");
    for (t, s, l) in &nodes {
        let _ = writeln!(out, "    ({t}, {s}, {l}),");
    }
    out.push_str("];\n");

    out.push_str("static RULE_ARGS: &[u16] = &[\n");
    for chunk in rule_args.chunks(16) {
        out.push_str("    ");
        for v in chunk {
            let _ = write!(out, "{v}, ");
        }
        out.push('\n');
    }
    out.push_str("];\n");

    out.push_str("static RULES: &[(u8, u16, u8)] = &[\n");
    for (t, s, l) in &rules {
        let _ = writeln!(out, "    ({t}, {s}, {l}),");
    }
    out.push_str("];\n");

    out.push_str("static GUARDS: &[(u16, u16)] = &[\n");
    for (id, cond) in &guards {
        let _ = writeln!(out, "    ({id}, {cond}),");
    }
    out.push_str("];\n");

    out.push_str("static STANDARD: &[(u16, u16, bool)] = &[\n");
    for (id, rule, need_quot) in &standard {
        let _ = writeln!(out, "    ({id}, {rule}, {need_quot}),");
    }
    out.push_str("];\n");

    out.push_str(
        r#"
#[inline]
fn node_slice(idx: usize) -> (u8, &'static [u16]) {
    let (tag, start, len) = NODES[idx];
    let s = start as usize;
    (tag, &NODE_ARGS[s..s + len as usize])
}

#[inline]
fn rule_slice(tag: u8, start: u16, len: u8) -> (u8, &'static [u16]) {
    let s = start as usize;
    (tag, &RULE_ARGS[s..s + len as usize])
}

#[inline]
fn find_child(parent: u16, kind: u8, seg: &str) -> u16 {
    let (start, end) = NAME_RANGES[parent as usize];
    if start == end {
        return 0;
    }
    let slice = &NAMES[start as usize..end as usize];
    match slice.binary_search_by(|e| (e.1, e.2).cmp(&(kind, seg))) {
        Ok(off) => start + off as u16,
        Err(_) => 0,
    }
}

#[inline]
fn fmt_u64(mut n: u64, buf: &mut [u8; 20]) -> &str {
    if n == 0 {
        return "0";
    }
    let mut pos = buf.len();
    while n != 0 {
        pos -= 1;
        buf[pos] = b'0' + (n % 10) as u8;
        n /= 10;
    }
    // SAFETY-free ASCII digits conversion.
    std::str::from_utf8(&buf[pos..]).unwrap()
}

fn symbols(view: &IrView<'_>) -> Vec<u16> {
    let n = view.n_names() as usize;
    let mut ids = Vec::with_capacity(n);
    let mut buf = [0u8; 20];
    for i in 0..view.n_names() {
        let id = match view.name(i) {
            Some(NameRef::Str { parent, seg }) => {
                let pid = ids[parent as usize];
                if parent != 0 && pid == 0 {
                    0
                } else {
                    find_child(pid, b's', seg)
                }
            }
            Some(NameRef::Num { parent, num }) => {
                let pid = ids[parent as usize];
                if parent != 0 && pid == 0 {
                    0
                } else {
                    find_child(pid, b'n', fmt_u64(num, &mut buf))
                }
            }
            _ => 0,
        };
        ids.push(id);
    }
    ids
}

fn bindings(view: &IrView<'_>, names: &[u16]) -> [usize; N_NAMES] {
    let mut bound = [0usize; N_NAMES];
    for i in 0..view.n_decls() {
        let mut bind = |n: u32| {
            let id = names[n as usize] as usize;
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
    names: &'a [u16],
    bound: &'a [usize; N_NAMES],
    params: u32,
}

impl Matcher<'_, '_> {
    fn level(&self, expected: usize, actual: u32) -> bool {
        let (tag, fields) = node_slice(expected);
        match (tag, fields, self.view.level(actual)) {
            (b'z', [], Some(LevelRef::Zero)) => true,
            (b'p', &[p], Some(LevelRef::Param(n))) => self
                .view
                .name_list_at(self.params + u32::from(p))
                .is_some_and(|m| self.view.name_eq(n, m)),
            (b's', &[a], Some(LevelRef::Succ(x))) => self.level(a as usize, x),
            (b'm', &[a, b], Some(LevelRef::Max(x, y)))
            | (b'i', &[a, b], Some(LevelRef::IMax(x, y))) => {
                self.level(a as usize, x) && self.level(b as usize, y)
            }
            _ => false,
        }
    }

    fn expr(&self, expected: usize, actual: u32) -> bool {
        let (tag, fields) = node_slice(expected);
        match (tag, fields, self.view.expr(actual)) {
            (b'v', &[i], Some(ExprRef::BVar(j))) => i as usize == j as usize,
            (b't', &[u], Some(ExprRef::Sort(l))) => self.level(u as usize, l),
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
                        .all(|(l, &u)| self.level(u as usize, l))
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
                self.expr(a as usize, x) && self.expr(b as usize, y)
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
                nd as usize == non_dep as usize
                    && self.expr(a as usize, ty)
                    && self.expr(b as usize, val)
                    && self.expr(c as usize, body)
            }
            (b'k', &[i], Some(ExprRef::LitNat(digits))) => DIGITS[i as usize] == digits,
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
                    && field_idx as usize == field as usize
                    && self.expr(s as usize, struct_expr)
            }
            _ => false,
        }
    }

    fn matches(&mut self, tag: u8, fields: &[u16], index: usize, seen: &[usize; N_RULES + 1]) -> bool {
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
        if arity as usize != len as usize {
            return false;
        }
        self.params = start;
        let deps = match tag {
            b'I' => &tail[3 + 2 * tail[2] as usize..],
            b'D' => &tail[1..],
            _ => tail,
        };
        if !deps.iter().all(|&d| seen[d as usize] != 0 && seen[d as usize] < index)
            || !self.expr(ty as usize, typ)
        {
            return false;
        }
        match decl {
            DeclRef::Def { val, .. } => self.expr(tail[0] as usize, val),
            DeclRef::Induct {
                num_params,
                ind_type_start,
                ..
            } => {
                let Some(t) = self.view.ind_type(ind_type_start) else {
                    return false;
                };
                num_params as usize == tail[0] as usize
                    && self.bound[tail[1] as usize] == 0
                    && t.ctor_len as usize == tail[2] as usize
                    && (0..t.ctor_len).all(|i| {
                        let name = tail[3 + 2 * i as usize];
                        let ty = tail[4 + 2 * i as usize];
                        self.view.ind_ctor(t.ctor_start + i).is_some_and(|c| {
                            self.names[c.name as usize] == name
                                && self.bound[name as usize] == index
                                && self.expr(ty as usize, c.ty)
                        })
                    })
            }
            _ => true,
        }
    }
}

fn valid_with(view: &IrView<'_>) -> bool {
    let names = symbols(view);
    let bound = bindings(view, &names);
    let mut matcher = Matcher {
        view,
        names: &names,
        bound: &bound,
        params: 0,
    };
    let mut seen = [0usize; N_RULES + 1];
    let mut good = [false; N_NAMES];
    for (r_idx, &(raw_tag, start, len)) in RULES.iter().enumerate() {
        let (tag, fields) = rule_slice(raw_tag, start, len);
        let id = fields[0] as usize;
        let index = bound[id];
        if index != 0
            && index <= view.n_decls() as usize
            && matcher.matches(tag, fields, index, &seen)
        {
            good[id] = true;
            if tag == b'I' {
                for i in 0..fields[5] as usize {
                    good[fields[6 + 2 * i] as usize] = true;
                }
            }
            seen[r_idx + 1] = index;
        }
    }
    for &(id, rule, need_quot) in STANDARD {
        let index = bound[id as usize];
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
        ) && (seen[rule as usize] != index
            || (need_quot && !(0..pos).any(|i| matches!(view.decl(i), Some(DeclRef::Quot)))))
        {
            return false;
        }
    }
    GUARDS
        .iter()
        .all(|&(id, cond)| bound[id as usize] == 0 || good[id as usize] || (cond != 0 && bound[cond as usize] == 0))
}

/// Call after wire validation, before loading any declaration into the VM.
pub(super) fn valid_prelude(view: &IrView<'_>) -> bool {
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
    valid_with(view)
}
}
"#,
    );
    out
}

fn replace_once(src: &mut String, from: &str, to: &str, label: &str) {
    let n = src.matches(from).count();
    assert_eq!(n, 1, "patch {label} matched {n} times (expected 1)");
    *src = src.replacen(from, to, 1);
}

fn patch_vm(mut code: String) -> String {
    // Do not eagerly force `Nat.succ arg0` via `whnf`: `Nat.succ e` is already in WHNF
    // unless `e` is a numeral literal (forcing e.g. `Nat.add x 57344` recurses deep).
    replace_once(
        &mut code,
        "            if is_real_nat_succ {\n                if *vm_depth >= MAX_VM_DEPTH {\n                    return Err(ErrorKind::StackOverflow);\n                }\n                *vm_depth += 1;\n                let arg0 = self.arena.get(args_off)?;\n                self.stack.push_arr(\n                    &mut self.arena,\n                    &[\n                        e_orig,\n                        e,\n                        delta_bit | (W_NAT_SUCC << 4),\n                        steps,\n                        saved_scratch,\n                        args_off,\n                        args_len,\n                        head,\n                        0,\n                        0,\n                        0,\n                        F_WHNF,\n                    ],\n                )?;\n                return Ok(WhnfAppStep::Done(DispatchOut::PushAndRun(VmTask::Whnf {\n                    e: arg0,\n                    unfold_delta: true,\n                })));\n            }",
        "            if is_real_nat_succ {\n                let arg0 = self.arena.get(args_off)?;\n                if let ExprView::LitNat(sidx) = self.exprs.view(&self.arena, arg0)? {\n                    let m2 = self.arena.mark();\n                    let next_lit = (|| -> Result<Option<u32>, ErrorKind> {\n                        let Some(v) = BigNatSlice::from_interned_str(&mut self.arena, &self.pool, sidx)? else {\n                            return Ok(None);\n                        };\n                        let sv = BigNatSlice::add_u32(&mut self.arena, v, 1)?;\n                        let sid = BigNatSlice::to_interned_str(&mut self.arena, &mut self.pool, sv)?;\n                        Ok(Some(self.exprs.mk_lit_nat_sid(&mut self.arena, sid)?))\n                    })();\n                    self.arena.reset(m2);\n                    if let Some(red) = next_lit? {\n                        return Ok(WhnfAppStep::Continue(red));\n                    }\n                }\n            }",
        "vm_nat_succ_lazy",
    );
    // Lean 4.32.2+ `String.ofByteArray` / `String.ofList` support in `expand_lit_str`,
    // `finish_rec_ctor_step` (`W_REC_MAJOR`), and `W_PROJ`. Keeps exact `String.mk`
    // behavior whenever `String`'s constructor is `String.mk`.
    replace_once(
        &mut code,
        "    #[cold]\n    #[inline(never)]\n    fn expand_lit_str(&mut self, sidx: u32) -> Result<Option<u32>, ErrorKind> {\n        if !self.env.contains(&self.arena, self.nm_string_mk)?",
        "    fn string_is_mk_ctor(&self) -> Result<bool, ErrorKind> {\n        let Some(s_entry) = self.env.lookup(&self.arena, self.nm_string)? else {\n            return Ok(false);\n        };\n        if self.env.read_header(&self.arena, s_entry)?.kind != CONST_INDUCT {\n            return Ok(false);\n        }\n        let ind = self.env.read_induct(&self.arena, s_entry)?;\n        if ind.ctors_len != 1 {\n            return Ok(false);\n        }\n        Ok(self.arena.get(ind.ctors_off)? == self.nm_string_mk)\n    }\n\n    #[cold]\n    #[inline(never)]\n    fn expand_lit_str(&mut self, sidx: u32) -> Result<Option<u32>, ErrorKind> {\n        let str_fn = if self.string_is_mk_ctor()? {\n            self.nm_string_mk\n        } else {\n            let nm_of_list = self.pool.intern_path(&mut self.arena, &[\"String\", \"ofList\"])?;\n            if self.env.contains(&self.arena, nm_of_list)? {\n                nm_of_list\n            } else {\n                self.nm_string_mk\n            }\n        };\n        if !self.env.contains(&self.arena, str_fn)?",
        "vm_str_expand_head",
    );
    replace_once(
        &mut code,
        "        let smk = self\n            .exprs\n            .mk_const(&mut self.arena, &self.levels, self.nm_string_mk, &[])?;\n        Ok(Some(self.exprs.mk_app(&mut self.arena, smk, list)?))",
        "        let smk = self\n            .exprs\n            .mk_const(&mut self.arena, &self.levels, str_fn, &[])?;\n        Ok(Some(self.exprs.mk_app(&mut self.arena, smk, list)?))",
        "vm_str_expand_tail",
    );
    replace_once(
        &mut code,
        "        let prefix_len = rec.num_params + rec.num_motives + rec.num_minors;\n        let major_idx = prefix_len + rec.num_indices;\n\n        let m2 = self.arena.mark();",
        "        if rec.ind_name == self.nm_string && !self.string_is_mk_ctor()? {\n            if let ExprView::LitStr(sidx) = self.exprs.view(&self.arena, major)? {\n                if let Some(exp) = self.expand_lit_str(sidx)? {\n                    if *vm_depth >= MAX_VM_DEPTH {\n                        return Err(ErrorKind::StackOverflow);\n                    }\n                    *vm_depth += 1;\n                    let delta_bit = u32::from(unfold_delta);\n                    self.stack.push_arr(\n                        &mut self.arena,\n                        &[\n                            e_orig, e, delta_bit | (W_REC_MAJOR << 4), steps, saved_scratch,\n                            args_off, args_len, rec_entry, head, 0, 0, F_WHNF,\n                        ],\n                    )?;\n                    return Ok(DispatchOut::PushAndRun(VmTask::Whnf {\n                        e: exp,\n                        unfold_delta: true,\n                    }));\n                }\n            }\n        }\n        let prefix_len = rec.num_params + rec.num_motives + rec.num_minors;\n        let major_idx = prefix_len + rec.num_indices;\n\n        let m2 = self.arena.mark();",
        "vm_str_rec_major",
    );
    replace_once(
        &mut code,
        "                if let ExprView::LitStr(sidx) = self.exprs.view(&self.arena, sw)? {\n                    if sname == self.nm_string && idx == 0 {\n                        if let Some(exp) = self.expand_lit_str(sidx)? {\n                            let (_, margs_off, margs_len) =\n                                expr_ops::collect_app_spine(&mut self.arena, &self.exprs, exp)?;\n                            if margs_len >= 1 {\n                                let field0 = self.arena.get(margs_off)?;\n                                return self.whnf_loop(\n                                    e_orig,\n                                    field0,\n                                    unfold_delta,\n                                    steps,\n                                    saved_scratch,\n                                    vm_depth,\n                                );\n                            }\n                        }\n                    }\n                    return self.finish_whnf(e_orig, unfold_delta, cur_e, saved_scratch);\n                }",
        "                if let ExprView::LitStr(sidx) = self.exprs.view(&self.arena, sw)? {\n                    if sname == self.nm_string {\n                        if self.string_is_mk_ctor()? {\n                            if idx == 0 {\n                                if let Some(exp) = self.expand_lit_str(sidx)? {\n                                    let (_, margs_off, margs_len) =\n                                        expr_ops::collect_app_spine(&mut self.arena, &self.exprs, exp)?;\n                                    if margs_len >= 1 {\n                                        let field0 = self.arena.get(margs_off)?;\n                                        return self.whnf_loop(\n                                            e_orig,\n                                            field0,\n                                            unfold_delta,\n                                            steps,\n                                            saved_scratch,\n                                            vm_depth,\n                                        );\n                                    }\n                                }\n                            }\n                        } else if let Some(exp) = self.expand_lit_str(sidx)? {\n                            if *vm_depth >= MAX_VM_DEPTH {\n                                return Err(ErrorKind::StackOverflow);\n                            }\n                            *vm_depth += 1;\n                            self.stack.push_arr(\n                                &mut self.arena,\n                                &[\n                                    e_orig, cur_e, delta_bit | (W_PROJ << 4), steps, saved_scratch,\n                                    args_off, args_len, sname, idx, 0, 0, F_WHNF,\n                                ],\n                            )?;\n                            return Ok(DispatchOut::PushAndRun(VmTask::Whnf {\n                                e: exp,\n                                unfold_delta: true,\n                            }));\n                        }\n                    }\n                    return self.finish_whnf(e_orig, unfold_delta, cur_e, saved_scratch);\n                }",
        "vm_str_proj",
    );
    // Lean 4 `infer_proj` allows projections on recursive 1-type, 1-ctor, 0-index inductives;
    // `Prop -> Type` projection and `struct_eta`/`unit_like` `!ind.is_rec` guards stay strict.
    replace_once(
        &mut code,
        "                let ind = self.env.read_induct(&self.arena, ind_entry)?;\n                if ind.is_rec\n                    || ind.all_names_len != 1\n                    || ind.ctors_len != 1\n                    || ind.num_indices != 0\n                {",
        "                let ind = self.env.read_induct(&self.arena, ind_entry)?;\n                if ind.all_names_len != 1\n                    || ind.ctors_len != 1\n                    || ind.num_indices != 0\n                {",
        "vm_proj_allow_rec",
    );
    // Lean 4's kernel unfolds `TheoremInfo` bodies when a recursor major premise
    // is blocked on a proof theorem (e.g. `Rat.instEncodable._proof_1` -> `And.intro`).
    // Axioms, opaques, and general WHNF/defeq stay strictly non-unfolded.
    replace_once(
        &mut code,
        "        if let Some(red) = reduced_opt? {\n            return self.whnf_loop(e_orig, red, unfold_delta, steps, saved_scratch, vm_depth);\n        }\n\n        // Lean 4 `to_cnstr_when_structure`:",
        "        if let Some(red) = reduced_opt? {\n            return self.whnf_loop(e_orig, red, unfold_delta, steps, saved_scratch, vm_depth);\n        }\n\n        let m_thm = self.arena.mark();\n        let thm_next = (|| -> Result<Option<u32>, ErrorKind> {\n            let (mhead, margs_off, margs_len) =\n                expr_ops::collect_app_spine(&mut self.arena, &self.exprs, major)?;\n            let ExprView::Const { name, ls_off, ls_len } = self.exprs.view(&self.arena, mhead)? else {\n                return Ok(None);\n            };\n            let Some(entry_off) = self.env.lookup(&self.arena, name)? else {\n                return Ok(None);\n            };\n            let hdr = self.env.read_header(&self.arena, entry_off)?;\n            if hdr.kind != CONST_THM || hdr.val_or_extra0 == SENTINEL || hdr.lparams_len != ls_len {\n                return Ok(None);\n            }\n            let inst = expr_ops::subst_expr_levels(\n                &mut self.arena, &mut self.levels, &mut self.exprs, &mut self.stack,\n                &mut self.dag_scratch, hdr.val_or_extra0, hdr.lparams_off, hdr.lparams_len,\n                ls_off, ls_len,\n            )?;\n            let next_e = if margs_len > 0 {\n                if matches!(self.exprs.view(&self.arena, inst)?, ExprView::Lam { .. }) {\n                    self.beta_reduce_spine(inst, margs_off, margs_len)?\n                } else {\n                    self.exprs.mk_apps_arena(&mut self.arena, inst, margs_off, margs_len)?\n                }\n            } else {\n                inst\n            };\n            Ok(Some(next_e))\n        })();\n        self.arena.reset(m_thm);\n        if let Some(next_major) = thm_next? {\n            if *vm_depth >= MAX_VM_DEPTH {\n                return Err(ErrorKind::StackOverflow);\n            }\n            *vm_depth += 1;\n            let delta_bit = u32::from(unfold_delta);\n            self.stack.push_arr(\n                &mut self.arena,\n                &[\n                    e_orig, e, delta_bit | (W_REC_MAJOR << 4), steps, saved_scratch,\n                    args_off, args_len, rec_entry, head, 0, 0, F_WHNF,\n                ],\n            )?;\n            return Ok(DispatchOut::PushAndRun(VmTask::Whnf {\n                e: next_major,\n                unfold_delta: true,\n            }));\n        }\n\n        // Lean 4 `to_cnstr_when_structure`:",
        "vm_rec_major_unfold_thm",
    );
    // Lean 4 `is_def_eq_unit_like` fallback parity in scalar VM.
    replace_once(
        &mut code,
        "const DE_TEL_DOM: u32 = 28;",
        "const DE_TEL_DOM: u32 = 28;\nconst DE_UNIT_INFER_A: u32 = 29;\nconst DE_UNIT_WHNF_A: u32 = 30;\nconst DE_UNIT_INFER_B: u32 = 31;\nconst DE_UNIT_TY_EQ: u32 = 32;",
        "vm_unit_consts",
    );
    replace_once(
        &mut code,
        "            | DE_SETA_INFER_O\n    )",
        "            | DE_SETA_INFER_O\n            | DE_UNIT_INFER_A\n            | DE_UNIT_WHNF_A\n            | DE_UNIT_INFER_B\n    )",
        "vm_unit_catch",
    );
    replace_once(
        &mut code,
        "            if !cur_side1 {\n                cur_side1 = true;\n            } else {\n                return self.finish_defeq(a_orig, b_orig, saved_scratch, false);\n            }",
        "            if !cur_side1 {\n                cur_side1 = true;\n            } else {\n                if !matches!(\n                    self.exprs.view(&self.arena, t)?,\n                    ExprView::Sort(_) | ExprView::Forall { .. } | ExprView::LitNat(_) | ExprView::LitStr(_)\n                ) && !matches!(\n                    self.exprs.view(&self.arena, s)?,\n                    ExprView::Sort(_) | ExprView::Forall { .. } | ExprView::LitNat(_) | ExprView::LitStr(_)\n                ) {\n                    return self.push_defeq_and_run(\n                        a_orig, b_orig, t, s, DE_UNIT_INFER_A, delta_steps, saved_scratch,\n                        0, 0, 0, 0, 0, VmTask::Infer(t), vm_depth,\n                    );\n                }\n                return self.finish_defeq(a_orig, b_orig, saved_scratch, false);\n            }",
        "vm_unit_enter",
    );
    replace_once(
        &mut code,
        "                self.defeq_binder_tel_step(\n                    a_orig,\n                    b_orig,\n                    t,\n                    s,\n                    tel_off,\n                    count,\n                    idx + 1,\n                    saved_lctx,\n                    delta_steps,\n                    saved_scratch,\n                    vm_depth,\n                )\n            }\n\n            _ => {",
        "                self.defeq_binder_tel_step(\n                    a_orig,\n                    b_orig,\n                    t,\n                    s,\n                    tel_off,\n                    count,\n                    idx + 1,\n                    saved_lctx,\n                    delta_steps,\n                    saved_scratch,\n                    vm_depth,\n                )\n            }\n\n            DE_UNIT_INFER_A => match val {\n                VmVal::ErrCaught => self.finish_defeq(a_orig, b_orig, saved_scratch, false),\n                VmVal::Word(t_ty) => self.push_defeq_and_run(\n                    a_orig, b_orig, t, s, DE_UNIT_WHNF_A, delta_steps, saved_scratch,\n                    0, 0, 0, 0, 0, VmTask::Whnf { e: t_ty, unfold_delta: true }, vm_depth,\n                ),\n                _ => Err(ErrorKind::Other),\n            },\n\n            DE_UNIT_WHNF_A => match val {\n                VmVal::ErrCaught => self.finish_defeq(a_orig, b_orig, saved_scratch, false),\n                VmVal::Word(t_ty_w) => {\n                    let is_unit = (|| -> Result<bool, ErrorKind> {\n                        let (ty_head, _, ty_args_len) =\n                            expr_ops::collect_app_spine(&mut self.arena, &self.exprs, t_ty_w)?;\n                        let ExprView::Const {\n                            name: ty_name,\n                            ls_off: ty_ls_off,\n                            ls_len: ty_ls_len,\n                        } = self.exprs.view(&self.arena, ty_head)?\n                        else {\n                            return Ok(false);\n                        };\n                        let Some(ind_entry) = self.env.lookup(&self.arena, ty_name)? else {\n                            return Ok(false);\n                        };\n                        if self.env.read_header(&self.arena, ind_entry)?.kind != CONST_INDUCT {\n                            return Ok(false);\n                        }\n                        let ind = self.env.read_induct(&self.arena, ind_entry)?;\n                        if ind.is_rec\n                            || ind.is_prop\n                            || ind.all_names_len != 1\n                            || ind.ctors_len != 1\n                            || ind.num_indices != 0\n                            || ty_args_len != ind.num_params\n                        {\n                            return Ok(false);\n                        }\n                        let ctor_name = self.arena.get(ind.ctors_off)?;\n                        let Some(c_entry) = self.env.lookup(&self.arena, ctor_name)? else {\n                            return Ok(false);\n                        };\n                        if self.env.read_ctor(&self.arena, c_entry)?.num_fields != 0 {\n                            return Ok(false);\n                        }\n                        let inst_sort = level::subst_level_arena(\n                            &mut self.arena,\n                            &mut self.levels,\n                            &mut self.stack,\n                            ind.sort_level,\n                            ind.lparams_off,\n                            ind.lparams_len,\n                            ty_ls_off,\n                            ty_ls_len,\n                        )?;\n                        let norm_sort = level::normalize(\n                            &mut self.arena,\n                            &mut self.levels,\n                            &mut self.stack,\n                            inst_sort,\n                        )?;\n                        Ok(!self.levels.is_zero(&self.arena, norm_sort)?)\n                    })();\n                    self.arena.reset(saved_scratch);\n                    if is_unit? {\n                        self.push_defeq_and_run(\n                            a_orig, b_orig, t, s, DE_UNIT_INFER_B, delta_steps, saved_scratch,\n                            t_ty_w, 0, 0, 0, 0, VmTask::Infer(s), vm_depth,\n                        )\n                    } else {\n                        self.finish_defeq(a_orig, b_orig, saved_scratch, false)\n                    }\n                }\n                _ => Err(ErrorKind::Other),\n            },\n\n            DE_UNIT_INFER_B => match val {\n                VmVal::ErrCaught => self.finish_defeq(a_orig, b_orig, saved_scratch, false),\n                VmVal::Word(s_ty) => self.push_defeq_and_run(\n                    a_orig, b_orig, t, s, DE_UNIT_TY_EQ, delta_steps, saved_scratch,\n                    0, 0, 0, 0, 0, VmTask::DefEq { a: e0, b: s_ty }, vm_depth,\n                ),\n                _ => Err(ErrorKind::Other),\n            },\n\n            DE_UNIT_TY_EQ => {\n                let VmVal::Word(eq) = val else {\n                    return Err(ErrorKind::Other);\n                };\n                self.finish_defeq(a_orig, b_orig, saved_scratch, eq != 0)\n            }\n\n            _ => {",
        "vm_unit_resume",
    );
    code
}

fn patch_decls(mut rules: String) -> String {
    // Lean 4 skips strict positivity, nested-aux fallback failures, and non-Prop
    // field universe bounds on `is_unsafe` inductives while still validating sorts,
    // params, ctor return heads/arity, lparams, duplicate names, and unsafe taint.
    replace_once(
        &mut rules,
        "        let mut any_recursive = false;",
        "        let mut any_recursive = is_unsafe;",
        "unsafe_any_recursive",
    );
    replace_once(
        &mut rules,
        "                            // Universe check for non-Prop inductives\n                            if !ind_is_prop {",
        "                            // Universe check for non-Prop inductives\n                            if !ind_is_prop && !is_unsafe {",
        "unsafe_field_univ",
    );
    replace_once(
        &mut rules,
        "                while ri < ret_indices_len {",
        "                while !is_unsafe && ri < ret_indices_len {",
        "unsafe_ret_indices",
    );
    replace_once(
        &mut rules,
        "                    if self.expr_mentions_any_const(ty, all_names_off, all_names_len)? {\n                        self.lctx.pop_to(&mut self.arena, saved_lctx)?;\n                        return Err(ErrorKind::InvalidInduct);\n                    }",
        "                    if !is_unsafe && self.expr_mentions_any_const(ty, all_names_off, all_names_len)? {\n                        self.lctx.pop_to(&mut self.arena, saved_lctx)?;\n                        return Err(ErrorKind::InvalidInduct);\n                    }",
        "unsafe_neg_occ",
    );
    replace_once(
        &mut rules,
        "            if target_idx != SENTINEL {\n                let ok_l = self.level_slices_eq(ls_off, ls_len, lparam_levels_off, lparams_len)?;\n                if !ok_l || args_len < num_params {\n                    self.lctx.pop_to(&mut self.arena, saved_lctx)?;\n                    return Err(ErrorKind::InvalidInduct);\n                }\n                let mut pi = 0u32;\n                while pi < num_params {\n                    let a = self.arena.get(args_off + pi)?;\n                    let p = self.arena.get(param_fexprs_off + pi)?;\n                    if !self.is_def_eq(a, p)? {\n                        self.lctx.pop_to(&mut self.arena, saved_lctx)?;\n                        return Err(ErrorKind::InvalidInduct);\n                    }\n                    pi += 1;\n                }\n                let idxs_off = args_off + num_params;\n                let idxs_len = args_len - num_params;\n                let mut ii = 0u32;\n                while ii < idxs_len {\n                    let ia = self.arena.get(idxs_off + ii)?;\n                    if self.expr_mentions_any_const(ia, all_names_off, all_names_len)? {\n                        self.lctx.pop_to(&mut self.arena, saved_lctx)?;\n                        return Err(ErrorKind::InvalidInduct);\n                    }\n                    ii += 1;\n                }\n                self.lctx.pop_to(&mut self.arena, saved_lctx)?;\n                let b_off = self.materialize_binders(binders_head, binders_count)?;\n                return Ok(Some((b_off, binders_count, target_idx, idxs_off, idxs_len)));\n            }",
        "            if target_idx != SENTINEL {\n                let ok_l = self.level_slices_eq(ls_off, ls_len, lparam_levels_off, lparams_len)?;\n                let mut direct_ok = ok_l && args_len >= num_params;\n                if !direct_ok && !is_unsafe {\n                    self.lctx.pop_to(&mut self.arena, saved_lctx)?;\n                    return Err(ErrorKind::InvalidInduct);\n                }\n                let mut pi = 0u32;\n                while direct_ok && pi < num_params {\n                    let a = self.arena.get(args_off + pi)?;\n                    let p = self.arena.get(param_fexprs_off + pi)?;\n                    if !self.is_def_eq(a, p)? {\n                        if !is_unsafe {\n                            self.lctx.pop_to(&mut self.arena, saved_lctx)?;\n                            return Err(ErrorKind::InvalidInduct);\n                        }\n                        direct_ok = false;\n                        break;\n                    }\n                    pi += 1;\n                }\n                let idxs_off = if direct_ok { args_off + num_params } else { 0 };\n                let idxs_len = if direct_ok { args_len - num_params } else { 0 };\n                let mut ii = 0u32;\n                while direct_ok && ii < idxs_len {\n                    let ia = self.arena.get(idxs_off + ii)?;\n                    if self.expr_mentions_any_const(ia, all_names_off, all_names_len)? {\n                        if !is_unsafe {\n                            self.lctx.pop_to(&mut self.arena, saved_lctx)?;\n                            return Err(ErrorKind::InvalidInduct);\n                        }\n                        direct_ok = false;\n                        break;\n                    }\n                    ii += 1;\n                }\n                if direct_ok {\n                    self.lctx.pop_to(&mut self.arena, saved_lctx)?;\n                    let b_off = self.materialize_binders(binders_head, binders_count)?;\n                    return Ok(Some((b_off, binders_count, target_idx, idxs_off, idxs_len)));\n                }\n            }",
        "unsafe_direct_rec",
    );
    replace_once(
        &mut rules,
        "        let tail = loop {\n            cur = self.whnf(cur)?;\n            match self.exprs.view(&self.arena, cur)? {\n                ExprView::Forall { name, bi, ty, body } => {\n                    if !is_unsafe && self.expr_mentions_any_const(ty, all_names_off, all_names_len)? {",
        "        let tail = loop {\n            cur = if is_unsafe { self.whnf_core(cur)? } else { self.whnf(cur)? };\n            match self.exprs.view(&self.arena, cur)? {\n                ExprView::Forall { name, bi, ty, body } => {\n                    if !is_unsafe && self.expr_mentions_any_const(ty, all_names_off, all_names_len)? {",
        "unsafe_positivity_whnf_core",
    );
    replace_once(
        &mut rules,
        "        self.lctx.pop_to(&mut self.arena, saved_lctx)?;\n        Err(ErrorKind::InvalidInduct)",
        "        self.lctx.pop_to(&mut self.arena, saved_lctx)?;\n        if is_unsafe {\n            return Ok(None);\n        }\n        Err(ErrorKind::InvalidInduct)",
        "unsafe_positivity_fallthrough",
    );
    replace_once(
        &mut rules,
        "                self.env\n                    .insert_thm(&mut self.arena, nm, lp_off, lparams_len, ty_e, 0)?;",
        "                let thm_val = if val_e < self.perm_floor { val_e } else { SENTINEL };\n                self.env\n                    .insert_thm(&mut self.arena, nm, lp_off, lparams_len, ty_e, thm_val)?;",
        "thm_store_pinned_val",
    );
    rules
}

fn main() {
    let src = "../lamb-kernel-core/src/decls.rs";
    println!("cargo:rerun-if-changed={src}");
    println!("cargo:rerun-if-changed=src/selected.rs");
    let rules = patch_decls(fs::read_to_string(src).unwrap());
    let adapter = fs::read_to_string("src/selected.rs").unwrap();
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    fs::write(
        out.join("decls.rs"),
        format!("#[allow(dead_code)] mod decls {{\n{rules}\n{adapter}\n}}\n"),
    )
    .unwrap();

    let vm_src = "../lamb-kernel-core/src/vm.rs";
    println!("cargo:rerun-if-changed={vm_src}");
    let vm_code = patch_vm(fs::read_to_string(vm_src).unwrap());
    fs::write(out.join("vm.rs"), format!("#[allow(dead_code)] mod vm {{\n{vm_code}\n}}\n")).unwrap();

    // Bake Prelude.table directly into static Rust arrays (zero runtime parsing/TLS).
    let table_path = "../../lean/LambKernel/Kernel/Prelude.table";
    println!("cargo:rerun-if-changed={table_path}");
    let table_src = fs::read_to_string(table_path).expect("failed to read Prelude.table");
    fs::write(out.join("prelude.rs"), emit_prelude(&table_src)).unwrap();
}
