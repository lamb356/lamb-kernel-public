//! Compile the frozen v1 rules privately and give the resident adapter access
//! to their private entry points. No source tree is modified. The exported
//! modules retain the v1 loader, canonical order, and ABI record formats.
use std::{env, fs, path::PathBuf};

fn read(name: &str) -> String {
    println!("cargo:rerun-if-changed={name}");
    fs::read_to_string(name).unwrap()
}

fn bake_prelude(table_text: &str, linear_lookup: bool) -> String {
    let mut names: Vec<(usize, u8, String)> = vec![(0, 0, String::new())];
    let mut nodes: Vec<(u8, Vec<usize>)> = vec![(0, vec![])];
    let mut digits: Vec<String> = Vec::new();
    let mut rules: Vec<(u8, Vec<usize>)> = Vec::new();
    let mut guards: Vec<(usize, usize)> = Vec::new();
    let mut standard: Vec<(usize, usize, bool)> = Vec::new();

    for line in table_text.lines() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let tag = line.as_bytes()[0];
        let mut fields = line.split_ascii_whitespace().skip(1);
        let num = |s: &str| s.parse::<usize>().expect("invalid primitive template");
        match tag {
            b'n' => {
                let parent = num(fields.next().unwrap());
                let key = fields.next().unwrap();
                names.push((parent, key.as_bytes()[0], key[1..].to_owned()));
            }
            b'k' => {
                nodes.push((tag, vec![digits.len()]));
                digits.push(fields.next().unwrap().to_owned());
            }
            b'R' => guards.push((num(fields.next().unwrap()), fields.next().map_or(0, num))),
            b'V' => standard.push((
                num(fields.next().unwrap()),
                num(fields.next().unwrap()),
                fields.next() == Some("1"),
            )),
            b'I' | b'D' | b'A' | b'P' => rules.push((tag, fields.map(num).collect())),
            _ => nodes.push((tag, fields.map(num).collect())),
        }
    }

    use std::fmt::Write as _;
    let mut out = String::with_capacity(table_text.len() * 3);
    out.push_str("use crate::ir::{DeclRef, DeclSafety, ExprRef, IrView, LevelRef, NameRef};\n");
    out.push_str("const P_NAMES: &[(usize, u8, &str)] = &[\n");
    for (p, k, s) in &names {
        let _ = writeln!(out, "    ({p}, {k}, {s:?}),");
    }
    out.push_str("];\nconst P_DIGITS: &[&str] = &[\n");
    for d in &digits {
        let _ = writeln!(out, "    {d:?},");
    }
    out.push_str("];\nconst P_NODES: &[(u8, &[usize])] = &[\n");
    for (t, fs) in &nodes {
        let _ = writeln!(out, "    ({t}, &{fs:?}),");
    }
    out.push_str("];\nconst P_RULES: &[(u8, &[usize])] = &[\n");
    for (t, fs) in &rules {
        let _ = writeln!(out, "    ({t}, &{fs:?}),");
    }
    out.push_str("];\nconst P_GUARDS: &[(usize, usize)] = &[\n");
    for (a, b) in &guards {
        let _ = writeln!(out, "    ({a}, {b}),");
    }
    out.push_str("];\nconst P_STANDARD: &[(usize, usize, bool)] = &[\n");
    for (a, b, c) in &standard {
        let _ = writeln!(out, "    ({a}, {b}, {c}),");
    }
    out.push_str("];\n");

    let lookup_expr = if linear_lookup {
        "P_NAMES.iter().position(|x| *x == (id, kind, seg)).unwrap_or(0)"
    } else {
        "P_NAMES.binary_search(&(id, kind, seg)).unwrap_or(0)"
    };
    let _ = write!(
        out,
        r#"
fn symbols(view: &IrView<'_>) -> Vec<usize> {{
    let mut ids = Vec::with_capacity(view.n_names() as usize);
    for i in 0..view.n_names() {{
        let lookup = |parent: u32, kind: u8, seg: &str| {{
            let id = ids[parent as usize];
            if parent != 0 && id == 0 {{
                0
            }} else {{
                {lookup_expr}
            }}
        }};
        let id = match view.name(i) {{
            Some(NameRef::Str {{ parent, seg }}) => lookup(parent, b's', seg),
            Some(NameRef::Num {{ parent, num }}) => lookup(parent, b'n', &num.to_string()),
            _ => 0,
        }};
        ids.push(id);
    }}
    ids
}}
fn bindings(view: &IrView<'_>, names: &[usize]) -> Vec<usize> {{
    let mut bound = vec![0; P_NAMES.len()];
    for i in 0..view.n_decls() {{
        let mut bind = |n: u32| {{
            let id = names[n as usize];
            if id != 0 {{
                bound[id] = if bound[id] == 0 {{ i as usize + 1 }} else {{ usize::MAX }};
            }}
        }};
        match view.decl(i) {{
            Some(
                DeclRef::Axiom {{ name, .. }}
                | DeclRef::Def {{ name, .. }}
                | DeclRef::Thm {{ name, .. }}
                | DeclRef::Opaque {{ name, .. }},
            ) => bind(name),
            Some(DeclRef::Induct {{ ind_type_start, ind_type_len, .. }}) => {{
                for j in ind_type_start..ind_type_start + ind_type_len {{
                    if let Some(ty) = view.ind_type(j) {{
                        bind(ty.name);
                        for k in ty.ctor_start..ty.ctor_start + ty.ctor_len {{
                            if let Some(c) = view.ind_ctor(k) {{
                                bind(c.name);
                            }}
                        }}
                    }}
                }}
            }}
            Some(DeclRef::MutualDef {{ mut_def_start, mut_def_len }}) => {{
                for j in mut_def_start..mut_def_start + mut_def_len {{
                    if let Some(item) = view.mut_def(j) {{
                        bind(item.name);
                    }}
                }}
            }}
            Some(DeclRef::Quot) | None => (),
        }}
    }}
    bound
}}
struct Matcher<'a, 'ir> {{
    view: &'a IrView<'ir>,
    names: &'a [usize],
    bound: &'a [usize],
    params: u32,
}}
impl Matcher<'_, '_> {{
    fn level(&self, expected: usize, actual: u32) -> bool {{
        let (tag, fields) = P_NODES[expected];
        match (tag, fields, self.view.level(actual)) {{
            (b'z', &[], Some(LevelRef::Zero)) => true,
            (b'p', &[p], Some(LevelRef::Param(n))) => self
                .view
                .name_list_at(self.params + p as u32)
                .is_some_and(|m| self.view.name_eq(n, m)),
            (b's', &[a], Some(LevelRef::Succ(x))) => self.level(a, x),
            (b'm', &[a, b], Some(LevelRef::Max(x, y)))
            | (b'i', &[a, b], Some(LevelRef::IMax(x, y))) => self.level(a, x) && self.level(b, y),
            _ => false,
        }}
    }}
    fn expr(&self, expected: usize, actual: u32) -> bool {{
        let (tag, fields) = P_NODES[expected];
        match (tag, fields, self.view.expr(actual)) {{
            (b'v', &[i], Some(ExprRef::BVar(j))) => i == j as usize,
            (b't', &[u], Some(ExprRef::Sort(l))) => self.level(u, l),
            (b'c', &[id, ref ls @ ..], Some(ExprRef::Const {{ name, levels_start, levels_len }})) => {{
                self.names[name as usize] == id
                    && ls.len() == levels_len as usize
                    && self
                        .view
                        .level_list_iter(levels_start, levels_len)
                        .zip(ls)
                        .all(|(l, &u)| self.level(u, l))
            }}
            (b'a', &[a, b], Some(ExprRef::App {{ fn_expr: x, arg_expr: y }}))
            | (b'l', &[a, b], Some(ExprRef::Lam {{ ty: x, body: y, .. }}))
            | (b'f', &[a, b], Some(ExprRef::Forall {{ ty: x, body: y, .. }})) => {{
                self.expr(a, x) && self.expr(b, y)
            }}
            (b'e', &[nd, a, b, c], Some(ExprRef::Let {{ non_dep, ty, val, body, .. }})) => {{
                nd == non_dep as usize && self.expr(a, ty) && self.expr(b, val) && self.expr(c, body)
            }}
            (b'k', &[i], Some(ExprRef::LitNat(digits))) => P_DIGITS[i] == digits,
            (b'j', &[id, field, s], Some(ExprRef::Proj {{ type_name, field_idx, struct_expr }})) => {{
                self.names[type_name as usize] == id
                    && field_idx as usize == field
                    && self.expr(s, struct_expr)
            }}
            _ => false,
        }}
    }}
    fn matches(&mut self, tag: u8, fields: &[usize], index: usize, seen: &[usize]) -> bool {{
        let &[id, arity, ty, ref tail @ ..] = fields else {{ return false; }};
        let Some(decl) = self.view.decl((index - 1) as u32) else {{ return false; }};
        let (start, len, typ) = match decl {{
            DeclRef::Axiom {{ lparams_start: s, lparams_len: l, ty, is_unsafe: false, .. }}
                if matches!(tag, b'A' | b'P') => (s, l, ty),
            DeclRef::Thm {{ lparams_start: s, lparams_len: l, ty, .. }} if tag == b'P' => (s, l, ty),
            DeclRef::Def {{ lparams_start: s, lparams_len: l, ty, safety: DeclSafety::Safe, .. }}
                if tag == b'D' => (s, l, ty),
            DeclRef::Induct {{ lparams_start: s, lparams_len: l, ind_type_start, ind_type_len: 1, is_unsafe: false, .. }}
                if tag == b'I' => {{
                    let Some(t) = self.view.ind_type(ind_type_start) else {{ return false; }};
                    if self.names[t.name as usize] != id {{ return false; }}
                    (s, l, t.ty)
                }}
            _ => return false,
        }};
        if arity != len as usize {{ return false; }}
        self.params = start;
        let deps = match tag {{
            b'I' => &tail[3 + 2 * tail[2]..],
            b'D' => &tail[1..],
            _ => tail,
        }};
        if !deps.iter().all(|&d| seen[d] != 0 && seen[d] < index) || !self.expr(ty, typ) {{
            return false;
        }}
        match decl {{
            DeclRef::Def {{ val, .. }} => self.expr(tail[0], val),
            DeclRef::Induct {{ num_params, ind_type_start, .. }} => {{
                let Some(t) = self.view.ind_type(ind_type_start) else {{ return false; }};
                num_params as usize == tail[0]
                    && self.bound[tail[1]] == 0
                    && t.ctor_len as usize == tail[2]
                    && (0..t.ctor_len).all(|i| {{
                        let name = tail[3 + 2 * i as usize];
                        let ty = tail[4 + 2 * i as usize];
                        self.view.ind_ctor(t.ctor_start + i).is_some_and(|c| {{
                            self.names[c.name as usize] == name
                                && self.bound[name] == index
                                && self.expr(ty, c.ty)
                        }})
                    }})
            }}
            _ => true,
        }}
    }}
}}
pub(super) fn valid_prelude(view: &IrView<'_>) -> bool {{
    if !(1..view.n_names()).any(|i| {{
        matches!(
            view.name(i),
            Some(NameRef::Str {{
                parent: 0,
                seg: "Nat" | "Bool" | "String" | "propext" | "Classical" | "Quot"
            }})
        )
    }}) {{
        return true;
    }}
    let names = symbols(view);
    let bound = bindings(view, &names);
    let mut matcher = Matcher {{ view, names: &names, bound: &bound, params: 0 }};
    let mut seen = Vec::with_capacity(P_RULES.len() + 1);
    seen.push(0);
    let mut good = vec![false; P_NAMES.len()];
    for &(tag, fields) in P_RULES {{
        let id = fields[0];
        let index = bound[id];
        if index != 0 && index <= view.n_decls() as usize && matcher.matches(tag, fields, index, &seen) {{
            good[id] = true;
            if tag == b'I' {{
                for i in 0..fields[5] {{
                    good[fields[6 + 2 * i]] = true;
                }}
            }}
            seen.push(index);
        }} else {{
            seen.push(0);
        }}
    }}
    for &(id, rule, need_quot) in P_STANDARD {{
        let index = bound[id];
        if index == 0 {{ continue; }}
        if index > view.n_decls() as usize {{ return false; }}
        let pos = (index - 1) as u32;
        if matches!(view.decl(pos), Some(DeclRef::Axiom {{ is_unsafe: false, .. }}))
            && (seen[rule] != index
                || (need_quot && !(0..pos).any(|i| matches!(view.decl(i), Some(DeclRef::Quot)))))
        {{
            return false;
        }}
    }}
    P_GUARDS.iter().all(|&(id, cond)| bound[id] == 0 || good[id] || (cond != 0 && bound[cond] == 0))
}}
pub(super) fn protected(view: &IrView<'_>) -> Vec<bool> {{
    symbols(view).into_iter().map(|s| s != 0).collect()
}}
"#
    );
    out
}

fn replace_once(src: &mut String, from: &str, to: &str, label: &str) {
    let n = src.matches(from).count();
    assert_eq!(n, 1, "patch {label} matched {n} times (expected 1)");
    *src = src.replacen(from, to, 1);
}

fn patch_decls(mut rules: String) -> String {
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

fn patch_vm(mut code: String) -> String {
    replace_once(
        &mut code,
        "            if is_real_nat_succ {\n                if *vm_depth >= MAX_VM_DEPTH {\n                    return Err(ErrorKind::StackOverflow);\n                }\n                *vm_depth += 1;\n                let arg0 = self.arena.get(args_off)?;\n                self.stack.push_arr(\n                    &mut self.arena,\n                    &[\n                        e_orig,\n                        e,\n                        delta_bit | (W_NAT_SUCC << 4),\n                        steps,\n                        saved_scratch,\n                        args_off,\n                        args_len,\n                        head,\n                        0,\n                        0,\n                        0,\n                        F_WHNF,\n                    ],\n                )?;\n                return Ok(WhnfAppStep::Done(DispatchOut::PushAndRun(VmTask::Whnf {\n                    e: arg0,\n                    unfold_delta: true,\n                })));\n            }",
        "            if is_real_nat_succ {\n                let arg0 = self.arena.get(args_off)?;\n                if let ExprView::LitNat(sidx) = self.exprs.view(&self.arena, arg0)? {\n                    let m2 = self.arena.mark();\n                    let next_lit = (|| -> Result<Option<u32>, ErrorKind> {\n                        let Some(v) = BigNatSlice::from_interned_str(&mut self.arena, &self.pool, sidx)? else {\n                            return Ok(None);\n                        };\n                        let sv = BigNatSlice::add_u32(&mut self.arena, v, 1)?;\n                        let sid = BigNatSlice::to_interned_str(&mut self.arena, &mut self.pool, sv)?;\n                        Ok(Some(self.exprs.mk_lit_nat_sid(&mut self.arena, sid)?))\n                    })();\n                    self.arena.reset(m2);\n                    if let Some(red) = next_lit? {\n                        return Ok(WhnfAppStep::Continue(red));\n                    }\n                }\n            }",
        "vm_nat_succ_lazy",
    );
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
    replace_once(
        &mut code,
        "                let ind = self.env.read_induct(&self.arena, ind_entry)?;\n                if ind.is_rec\n                    || ind.all_names_len != 1\n                    || ind.ctors_len != 1\n                    || ind.num_indices != 0\n                {",
        "                let ind = self.env.read_induct(&self.arena, ind_entry)?;\n                if ind.all_names_len != 1\n                    || ind.ctors_len != 1\n                    || ind.num_indices != 0\n                {",
        "vm_proj_allow_rec",
    );
    replace_once(
        &mut code,
        "        if let Some(red) = reduced_opt? {\n            return self.whnf_loop(e_orig, red, unfold_delta, steps, saved_scratch, vm_depth);\n        }\n\n        // Lean 4 `to_cnstr_when_structure`:",
        "        if let Some(red) = reduced_opt? {\n            return self.whnf_loop(e_orig, red, unfold_delta, steps, saved_scratch, vm_depth);\n        }\n\n        let m_thm = self.arena.mark();\n        let thm_next = (|| -> Result<Option<u32>, ErrorKind> {\n            let (mhead, margs_off, margs_len) =\n                expr_ops::collect_app_spine(&mut self.arena, &self.exprs, major)?;\n            let ExprView::Const { name, ls_off, ls_len } = self.exprs.view(&self.arena, mhead)? else {\n                return Ok(None);\n            };\n            let Some(entry_off) = self.env.lookup(&self.arena, name)? else {\n                return Ok(None);\n            };\n            let hdr = self.env.read_header(&self.arena, entry_off)?;\n            if hdr.kind != CONST_THM || hdr.val_or_extra0 == SENTINEL || hdr.lparams_len != ls_len {\n                return Ok(None);\n            }\n            let inst = expr_ops::subst_expr_levels(\n                &mut self.arena, &mut self.levels, &mut self.exprs, &mut self.stack,\n                &mut self.dag_scratch, hdr.val_or_extra0, hdr.lparams_off, hdr.lparams_len,\n                ls_off, ls_len,\n            )?;\n            let next_e = if margs_len > 0 {\n                if matches!(self.exprs.view(&self.arena, inst)?, ExprView::Lam { .. }) {\n                    self.beta_reduce_spine(inst, margs_off, margs_len)?\n                } else {\n                    self.exprs.mk_apps_arena(&mut self.arena, inst, margs_off, margs_len)?\n                }\n            } else {\n                inst\n            };\n            Ok(Some(next_e))\n        })();\n        self.arena.reset(m_thm);\n        if let Some(next_major) = thm_next? {\n            if *vm_depth >= MAX_VM_DEPTH {\n                return Err(ErrorKind::StackOverflow);\n            }\n            *vm_depth += 1;\n            let delta_bit = u32::from(unfold_delta);\n            self.stack.push_arr(\n                &mut self.arena,\n                &[\n                    e_orig, e, delta_bit | (W_REC_MAJOR << 4), steps, saved_scratch,\n                    args_off, args_len, rec_entry, head, 0, 0, F_WHNF,\n                ],\n            )?;\n            return Ok(DispatchOut::PushAndRun(VmTask::Whnf {\n                e: next_major,\n                unfold_delta: true,\n            }));\n        }\n\n        // Lean 4 `to_cnstr_when_structure`:",
        "vm_rec_major_unfold_thm",
    );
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

fn main() {
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let mut code = String::new();
    for (name, extension) in [("decls", "replay"), ("vm", "snapshot"), ("primitives", "")] {
        let mut rules = read(&format!("../lamb-kernel-core/src/{name}.rs"));
        if name == "decls" {
            rules = patch_decls(rules);
        } else if name == "vm" {
            rules = patch_vm(rules);
        }
        let extra = if extension.is_empty() {
            String::new()
        } else {
            read(&format!("src/{extension}.rs"))
        };
        code.push_str(&format!(
            "#[allow(dead_code)] mod {name} {{\n{rules}\n{extra}\n}}\n"
        ));
    }
    let table_text = read("../../lean/LambKernel/Kernel/Prelude.table");
    let baked = bake_prelude(&table_text, false);
    code.push_str(&format!("#[allow(dead_code)] mod prelude {{\n{baked}\n}}\n"));
    // The differential oracle uses the frozen wire reader and the complete
    // original CLI admission policy, including prelude and budget failures.
    let boundary = read("../lamb-kernel-cli/src/boundary.rs")
        .replace("crate::prelude::", "crate::frozen_prelude::");
    code.push_str(&format!(
        "#[cfg(test)] mod frozen_check {{\n{boundary}\n}}\n"
    ));

    // The optional daemon-only supplement reuses the exact same matcher.
    // Its two new name-trie entries are appended (v1 IDs stay frozen),
    // so use exact tuple lookup instead of sorted lookup for this table.
    if env::var_os("CARGO_FEATURE_DAEMON_COMPAT_435").is_some() {
        let append_text = read("src/Prelude435.append");
        let mut combined = table_text.clone();
        if !combined.ends_with('\n') {
            combined.push('\n');
        }
        combined.push_str(&append_text);
        let baked435 = bake_prelude(&combined, true);
        code.push_str(&format!("#[allow(dead_code)] mod prelude435 {{\n{baked435}\n}}\n"));
    }

    // Keep every decoding step. Stop immediately before the old exporter's
    // canonicalize + pack call. Its input is the typed, interned expression DAG.
    let loader = read("../lamb-olean-adapter/src/loader.rs");
    let (load, _) = loader.split_once("    let raw_doc = IrDoc {").unwrap();
    // Keep the loader's validation, duplicate-resolution and traversal
    // rules verbatim. Substitute borrowed pending segments, short-stack
    // storage and dense indexes for already-interned constant names.
    let (imports, _) = load.split_once("/// Global interned Lean").unwrap();
    let (_, body) = load.split_once("    pub fn intern_dotted").unwrap();
    let load = format!(
        "{imports}use crate::index::{{ByName, FastMap, FastSet, NamePool, PoolName, PtrMap, PtrSet, Stack, Visiting}};\n\
        impl NamePool {{\n    pub fn intern_dotted{body}"
    );
    let load = load
        .replace(
            "use crate::region::{CompactedRegion, RegionChain};",
            "use crate::fast_region::FastRegionChain as RegionChain;\nuse lamb_olean_adapter::region::CompactedRegion;",
        )
        .replace(
            "match &self.names[id as usize] {\n                NameNode::Anon => break,\n                NameNode::Str { p, s } => {\n                    segs.push(s.clone());\n                    id = *p;\n                }\n                NameNode::Num { p, n } => {\n                    segs.push(n.to_string());\n                    id = *p;\n                }\n            }",
            "match self.entry(id) {\n                PoolName::Anon => break,\n                PoolName::Str { p, off, len } => {\n                    segs.push(self.str_at(off, len).to_owned());\n                    id = p;\n                }\n                PoolName::Num { p, n } => {\n                    segs.push(n.to_string());\n                    id = p;\n                }\n            }",
        )
        .replace(
            "match &self.names[id as usize] {\n                NameNode::Anon => break,\n                NameNode::Str { p, s } => {\n                    if s.is_empty()\n                        || s == \".\"\n                        || s == \"..\"\n                        || s.contains('/')\n                        || s.contains('\\\\')\n                        || s.contains('\\0')\n                    {\n                        return Err(OleanError::Format(format!(\n                            \"unsafe module path segment '{}'\",\n                            s\n                        )));\n                    }\n                    segs.push(s.as_str());\n                    id = *p;\n                }\n                NameNode::Num { .. } => {\n                    return Err(OleanError::Format(\n                        \"numeric segment not allowed in module path\".into(),\n                    ));\n                }\n            }",
            "match self.entry(id) {\n                PoolName::Anon => break,\n                PoolName::Str { p, off, len } => {\n                    let s = self.str_at(off, len);\n                    if s.is_empty()\n                        || s == \".\"\n                        || s == \"..\"\n                        || s.contains('/')\n                        || s.contains('\\\\')\n                        || s.contains('\\0')\n                    {\n                        return Err(OleanError::Format(format!(\n                            \"unsafe module path segment '{}'\",\n                            s\n                        )));\n                    }\n                    segs.push(s);\n                    id = p;\n                }\n                PoolName::Num { .. } => {\n                    return Err(OleanError::Format(\n                        \"numeric segment not allowed in module path\".into(),\n                    ));\n                }\n            }",
        )
        .replace("memo: &mut HashMap<u64, u32>", "memo: &mut PtrMap")
        .replace("name_memo: HashMap<u64, u32>", "name_memo: PtrMap")
        .replace("level_memo: HashMap<u64, u32>", "level_memo: PtrMap")
        .replace("expr_memo: HashMap<u64, u32>", "expr_memo: PtrMap")
        .replace("let mut name_memo = HashMap::new();", "let mut name_memo = PtrMap::new();")
        .replace("level_memo: HashMap::new(),", "level_memo: PtrMap::new(),")
        .replace("expr_memo: HashMap::new(),", "expr_memo: PtrMap::new(),")
        .replace("enum PendingName {\n        Str(u64, String),", "enum PendingName<'a> {\n        Str(u64, &'a [u8]),")
        .replace("let mut chain_stack: Vec<PendingName> = Vec::new();", "let mut chain_stack = Stack::new();")
        .replacen("let mut visiting: HashSet<u64> = HashSet::new();", "let mut visiting = Visiting::default();", 1)
        .replace("let seg = chain.read_string(ctor.obj(1)?)?.to_string();", "let seg = chain.read_string_bytes(ctor.obj(1)?)?;")
        .replace("pool.intern_str(parent_id, &seg)?", "pool.intern_str_bytes(parent_id, seg)?")
        .replace("const_ptrs: Vec<u64>,", "const_ptrs: Vec<u64>,")
        .replace(
            "struct ConstRef {\n    mod_idx: usize,\n    ci_tag: u8,\n    val_ptr: u64,\n}",
            "struct ConstRef {\n    mod_idx: usize,\n    cptr: u64,\n}",
        )
        .replace(
            "            let (ci_tag, val_ptr) = {\n                let ctor = modules[mod_idx].chain.read_ctor(cptr)?;\n                if ctor.tag > 7 || ctor.num_objs != 1 {\n                    return Err(OleanError::Format(format!(\n                        \"corrupt ConstantInfo at 0x{:x}: tag={} objs={}\",\n                        cptr, ctor.tag, ctor.num_objs\n                    )));\n                }\n                (ctor.tag, ctor.obj(0)?)\n            };\n            let cref = ConstRef {\n                mod_idx,\n                ci_tag,\n                val_ptr,\n            };",
            "            let cref = ConstRef { mod_idx, cptr };",
        )
        .replace(
            "    fn read_cval_ptrs(&self, cref: ConstRef) -> Result<(u64, u64, u64), OleanError> {\n        let chain = &self.modules[cref.mod_idx].chain;\n        let v = chain.read_ctor(cref.val_ptr)?;",
            "    #[inline(always)]\n    fn read_ci(chain: &RegionChain, cptr: u64) -> Result<(u8, u64), OleanError> {\n        let ctor = chain.read_ctor(cptr)?;\n        if ctor.tag > 7 || ctor.num_objs != 1 {\n            return Err(OleanError::Format(format!(\n                \"corrupt ConstantInfo at 0x{:x}: tag={} objs={}\",\n                cptr, ctor.tag, ctor.num_objs\n            )));\n        }\n        Ok((ctor.tag, ctor.obj(0)?))\n    }\n    fn read_cval_ptrs(&self, cref: ConstRef) -> Result<(u64, u64, u64), OleanError> {\n        let chain = &self.modules[cref.mod_idx].chain;\n        let (_, val_ptr) = Self::read_ci(chain, cref.cptr)?;\n        let v = chain.read_ctor(val_ptr)?;",
        )
        .replace("icref.ci_tag", "Self::read_ci(&self.modules[icref.mod_idx].chain, icref.cptr)?.0")
        .replace("icref.val_ptr", "Self::read_ci(&self.modules[icref.mod_idx].chain, icref.cptr)?.1")
        .replace("cref.ci_tag", "Self::read_ci(&self.modules[cref.mod_idx].chain, cref.cptr)?.0")
        .replace("cref.val_ptr", "Self::read_ci(&self.modules[cref.mod_idx].chain, cref.cptr)?.1")
        .replace("dref.ci_tag", "Self::read_ci(&self.modules[dref.mod_idx].chain, dref.cptr)?.0")
        .replace("dref.val_ptr", "Self::read_ci(&self.modules[dref.mod_idx].chain, dref.cptr)?.1")
        .replace("iref.ci_tag", "Self::read_ci(&self.modules[iref.mod_idx].chain, iref.cptr)?.0")
        .replace("iref.val_ptr", "Self::read_ci(&self.modules[iref.mod_idx].chain, iref.cptr)?.1")
        .replace("ctor_ref.ci_tag", "Self::read_ci(&self.modules[ctor_ref.mod_idx].chain, ctor_ref.cptr)?.0")
        .replace("ctor_ref.val_ptr", "Self::read_ci(&self.modules[ctor_ref.mod_idx].chain, ctor_ref.cptr)?.1")
        .replace(
            "fn should_replace_const(\n    modules: &mut [LoadedModule],\n    pool: &mut NamePool,\n    cname: u32,\n    new_ref: ConstRef,\n    prev_ref: ConstRef,\n) -> Result<bool, OleanError> {\n    if new_ref.ci_tag != 2 {",
            "fn should_replace_const(\n    modules: &mut [LoadedModule],\n    pool: &mut NamePool,\n    cname: u32,\n    new_ref: ConstRef,\n    prev_ref: ConstRef,\n) -> Result<bool, OleanError> {\n    let (new_tag, new_val) = EnvExporter::read_ci(&modules[new_ref.mod_idx].chain, new_ref.cptr)?;\n    if new_tag != 2 {",
        )
        .replace(
            "    match prev_ref.ci_tag {",
            "    let (prev_tag, prev_val) = EnvExporter::read_ci(&modules[prev_ref.mod_idx].chain, prev_ref.cptr)?;\n    match prev_tag {",
        )
        .replace("prev_ref.val_ptr", "prev_val")
        .replace("new_ref.val_ptr", "new_val")
        .replace("const_map: HashMap<u32, ConstRef>", "const_map: ByName<ConstRef>")
        .replace("const2mod: HashMap<u32, usize>", "const2mod: ByName<usize>")
        .replace("ByName<ConstRef> = HashMap::new()", "ByName<ConstRef> = ByName::new(pool.len())")
        .replace("ByName<usize> = HashMap::new()", "ByName<usize> = ByName::new(pool.len())")
        .replace("const2mod.entry(cname).or_insert(mod_idx);", "const2mod.insert_first(cname, mod_idx);")
        .replace("let mut const_names = Vec::with_capacity(cnames_arr.len());",
                 "name_memo.reserve(cnames_arr.len()); let mut const_names = Vec::with_capacity(cnames_arr.len());")
        .replace(
            "pub fn decode_name(\n    chain: &RegionChain,\n    root_ptr: u64,\n    pool: &mut NamePool,\n    memo: &mut PtrMap,\n) -> Result<u32, OleanError> {\n    if RegionChain::is_scalar(root_ptr) {\n        if RegionChain::unbox_scalar(root_ptr) == 0 {\n            return Ok(0);\n        }\n        return Err(OleanError::Format(format!(\n            \"invalid scalar Name tag {}\",\n            RegionChain::unbox_scalar(root_ptr)\n        )));\n    }\n    if let Some(&id) = memo.get(&root_ptr) {\n        return Ok(id);\n    }",
            "pub fn decode_name(\n    chain: &RegionChain,\n    root_ptr: u64,\n    pool: &mut NamePool,\n    memo: &mut PtrMap,\n) -> Result<u32, OleanError> {\n    if RegionChain::is_scalar(root_ptr) {\n        if RegionChain::unbox_scalar(root_ptr) == 0 {\n            return Ok(0);\n        }\n        return Err(OleanError::Format(format!(\n            \"invalid scalar Name tag {}\",\n            RegionChain::unbox_scalar(root_ptr)\n        )));\n    }\n    if let Some(id) = memo.get_copy(root_ptr) {\n        return Ok(id);\n    }\n    // 1-hop fast path: avoid Stack/Visiting setup when parent is already memoized or Anon.\n    let first_ctor = chain.read_ctor(root_ptr)?;\n    if first_ctor.tag == 1 && first_ctor.num_objs == 2 {\n        let p0 = first_ctor.obj(0)?;\n        let pid_opt = if RegionChain::is_scalar(p0) {\n            (RegionChain::unbox_scalar(p0) == 0).then_some(0u32)\n        } else {\n            memo.get_copy(p0)\n        };\n        if let Some(pid) = pid_opt {\n            let seg = chain.read_string_bytes(first_ctor.obj(1)?)?;\n            let id = pool.intern_str_bytes(pid, seg)?;\n            memo.insert(root_ptr, id);\n            return Ok(id);\n        }\n    }",
        )
        .replace("HashMap<", "FastMap<")
        .replace("HashSet<", "FastSet<")
        .replace("HashMap::new()", "FastMap::default()")
        .replace("HashSet::new()", "FastSet::default()")
        .replace(
            "    emitted_leaders: FastSet<u32>,\n    in_progress: FastSet<u32>,\n    quot_emitted: bool,",
            "    emitted_leaders: FastSet<u32>,\n    in_progress: FastSet<u32>,\n    quot_emitted: bool,\n    scratch_seen_expr: PtrSet,\n    scratch_seen_const: FastSet<u32>,\n    scratch_dep_stack: Vec<u64>,\n    scratch_lvl_visiting: PtrSet,\n    scratch_expr_visiting: PtrSet,",
        )
        .replace(
            "        emitted_leaders: FastSet::default(),\n        in_progress: FastSet::default(),\n        quot_emitted: false,",
            "        emitted_leaders: FastSet::default(),\n        in_progress: FastSet::default(),\n        quot_emitted: false,\n        scratch_seen_expr: PtrSet::default(),\n        scratch_seen_const: FastSet::default(),\n        scratch_dep_stack: Vec::new(),\n        scratch_lvl_visiting: PtrSet::default(),\n        scratch_expr_visiting: PtrSet::default(),",
        )
        .replace(
            "        let mut seen_expr: FastSet<u64> = FastSet::default();\n        let mut seen_const: FastSet<u32> = FastSet::default();\n        let mut stack: Vec<u64> = vec![root_ptr];",
            "        self.scratch_seen_expr.clear();\n        self.scratch_seen_const.clear();\n        self.scratch_dep_stack.clear();\n        self.scratch_dep_stack.push(root_ptr);\n        let seen_expr = &mut self.scratch_seen_expr;\n        let seen_const = &mut self.scratch_seen_const;\n        let stack = &mut self.scratch_dep_stack;",
        )
        .replace(
            "        let mut visiting: FastSet<u64> = FastSet::default();\n\n        while let Some((ptr, expanded)) = stack.pop() {\n            if RegionChain::is_scalar(ptr)",
            "        let mut visiting = std::mem::take(&mut self.scratch_lvl_visiting);\n        visiting.clear();\n        let res = (|| -> Result<u32, OleanError> {\n        while let Some((ptr, expanded)) = stack.pop() {\n            if RegionChain::is_scalar(ptr)",
        )
        .replace(
            "        self.modules[mod_idx]\n            .level_memo\n            .get(&root_ptr)\n            .copied()\n            .ok_or_else(|| OleanError::Format(\"failed to decode Level\".into()))",
            "        self.modules[mod_idx]\n            .level_memo\n            .get(&root_ptr)\n            .copied()\n            .ok_or_else(|| OleanError::Format(\"failed to decode Level\".into()))\n        })();\n        self.scratch_lvl_visiting = visiting;\n        res",
        )
        .replace(
            "        let mut visiting: FastSet<u64> = FastSet::default();\n\n        while let Some((ptr, expanded)) = stack.pop() {\n            if self.modules[mod_idx].expr_memo.contains_key(&ptr)",
            "        let mut visiting = std::mem::take(&mut self.scratch_expr_visiting);\n        visiting.clear();\n        let res = (|| -> Result<u32, OleanError> {\n        while let Some((ptr, expanded)) = stack.pop() {\n            if self.modules[mod_idx].expr_memo.contains_key(&ptr)",
        )
        .replace(
            "        self.modules[mod_idx]\n            .expr_memo\n            .get(&root_ptr)\n            .copied()\n            .ok_or_else(|| OleanError::Format(\"failed to decode Expr\".into()))",
            "        self.modules[mod_idx]\n            .expr_memo\n            .get(&root_ptr)\n            .copied()\n            .ok_or_else(|| OleanError::Format(\"failed to decode Expr\".into()))\n        })();\n        self.scratch_expr_visiting = visiting;\n        res",
        );
    let load = load
        .replace("    want_json: bool,\n", "")
        .replace("Result<ExportResult, OleanError>", "Result<crate::Loaded, OleanError>")
        .replace("fn load_from_path(olean_path: &Path, pool: &mut NamePool)",
                 "fn load_from_path(olean_path: &Path, pool: &mut NamePool, pinned: &mut bool, files: &mut Vec<PathBuf>)")
        .replace("let mut chain = RegionChain::new(main);",
                 r#"files.push(olean_path.to_path_buf());
                    *pinned &= main.header.lean_version == "4.35.0" && main.header.git_hash == crate::LEAN_435_GIT;
                    let mut chain = RegionChain::new(main);"#)
        .replace("if server_path.is_file() {",
                 "files.push(server_path.clone()); if server_path.is_file() {")
        .replace("if priv_path.is_file() {",
                 "files.push(priv_path.clone()); if priv_path.is_file() {")
        .replace("let mut pool = NamePool::new();", "let mut official_435 = true; let mut loaded_files = Vec::new(); let mut pool = NamePool::new();")
        .replace("LoadedModule::load_from_path(&path, &mut pool)?", "LoadedModule::load_from_path(&path, &mut pool, &mut official_435, &mut loaded_files)?");
    assert_eq!(
        load.matches("*pinned &=").count(),
        1,
        "missing module release check"
    );
    assert_eq!(
        load.matches("&mut official_435").count(),
        1,
        "missing import release check"
    );
    assert_eq!(
        load.matches("self.scratch_seen_expr.clear()").count(),
        1,
        "missing scratch_seen_expr optimization"
    );
    assert_eq!(
        load.matches("std::mem::take(&mut self.scratch_lvl_visiting)").count(),
        1,
        "missing scratch_lvl_visiting optimization"
    );
    assert_eq!(
        load.matches("std::mem::take(&mut self.scratch_expr_visiting)").count(),
        1,
        "missing scratch_expr_visiting optimization"
    );
    code.push_str(&format!(
        "#[allow(dead_code,unused_imports)] mod loader {{\n{load}\n
        Ok(crate::Loaded {{ raw_pool: exporter.pool, levels: exporter.levels, exprs: exporter.exprs, decls: exporter.decls, modules_loaded, lean_version, official_435, loaded_files }})
    }}\n}}\n"
    ));

    // Reuse the exact alpha-normalization and record layout, routing writes
    // to a bounded streaming digest instead of allocating a .lkir buffer.
    let codec = read("../lamb-olean-adapter/src/ir_codec.rs");
    let (_, canon) = codec.split_once("struct DocCanonBuilder").unwrap();
    let (canon, _) = canon
        .split_once("    let bin = pack_to_bin(&canon_doc)?;")
        .unwrap();
    let canon = canon
        .replace(
            "pub fn canonicalize_doc(doc: &IrDoc) -> Result<(IrDoc, Vec<u8>), OleanError>",
            "pub(super) fn project(doc: &IrDoc, decls: &[DeclNode]) -> IrDoc",
        )
        .replace("doc.decls.len()", "decls.len()")
        .replace("for d in &doc.decls", "for d in decls")
        .replace("HashMap::new()", "HashMap::default()");
    code.push_str(&format!(
        "mod canon {{\nuse crate::index::FastMap as HashMap;\nuse super::ir_codec::*;\n
        pub(super) fn canonical(doc: &IrDoc) -> IrDoc {{ project(doc, &doc.decls) }}
        struct DocCanonBuilder{canon}\ncanon_doc\n}}\n}}\n"
    ));
    let writer = read("../lamb-kernel-core/src/ir/writer.rs");
    let (_, records) = writer.split_once("    pub fn write_u32s").unwrap();
    fs::write(
        out.join("writer.rs"),
        format!("impl DigestWriter {{\n    pub fn write_u32s{records}"),
    )
    .unwrap();
    fs::write(out.join("native.rs"), code).unwrap();
}
