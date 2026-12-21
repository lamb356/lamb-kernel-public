// The scalar pass retains every original positivity, recursor, quotient,
// mutual and safety check. For an ordinary predecessor needed by that pass
// we can install its header provisionally. The host still checks the type
// and body in full. A strict backward-reference check covers *all* such
// rows, including type-only references hidden by a later reduction.
pub(crate) fn selected(
    ks: &mut KernelState<'_>,
    view: &IrView<'_>,
    scalar:&[bool],
) -> Result<(), ErrorKind> {
    ks.load_ir_view(view)?;
    ks.perm_floor = ks.arena.pos();
    ks.exprs.freeze_perm(ks.perm_floor);
    for i in 0..view.n_decls() {
        let decl = view.decl(i).ok_or(ErrorKind::MalformedIr)?;
        if scalar[view.rows[i as usize] as usize] {
            ks.add_decl(view, &decl, &mut [])?;
            continue;
        }
        let (name,ty,start,len)=match decl {
            DeclRef::Axiom {name,ty,lparams_start,lparams_len,is_unsafe:false}
            |DeclRef::Def {name,ty,lparams_start,lparams_len,safety:DeclSafety::Safe,..}
            |DeclRef::Thm {name,ty,lparams_start,lparams_len,..}
            |DeclRef::Opaque {name,ty,lparams_start,lparams_len,is_unsafe:false,..} =>
                (name,ty,lparams_start,lparams_len),
            _=>return Err(ErrorKind::Other),
        };
        let nm=ks.arena.get(ks.nmap_off+name)?;
        ks.check_not_declared(nm)?;
        let ty=ks.resolve_ir_expr(view,ty)?;
        let params=ks.alloc_and_check_lparams_perm(view,start,len,ks.nmap_off)?;
        match decl {
            DeclRef::Axiom{..} => {ks.env.insert_axiom(&mut ks.arena,nm,params,len,ty,false)?;}
            DeclRef::Def{val,hints,safety,..} => {
                let val=ks.resolve_ir_expr(view,val)?;
                ks.env.insert_def(&mut ks.arena,nm,params,len,ty,val,hints,safety)?;
            }
            DeclRef::Thm{..} => {ks.env.insert_thm(&mut ks.arena,nm,params,len,ty,SENTINEL)?;}
            DeclRef::Opaque{..} => {ks.env.insert_opaque(&mut ks.arena,nm,params,len,ty,0,false)?;}
            _=>return Err(ErrorKind::Other),
        }
    }
    Ok(())
}
