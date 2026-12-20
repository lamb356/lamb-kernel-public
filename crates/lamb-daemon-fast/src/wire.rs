//! Decode the resident worker's flat, postorder declaration DAG. Validation
//! of all cross references and bound variables precedes replay in the host
//! adapter. Unknown tags, overflow and malformed records decline the edit.
use crate::protocol::Json;
use lamb_kernel_core::ir::{BinderInfo, DeclSafety, RedHints};
use lamb_olean_adapter::{DeclNode, ExprNode, IrDoc, LevelNode, NameNode};

fn array(x: &Json) -> Option<&[Json]> {
    match x {
        Json::Array(xs) => Some(xs),
        _ => None,
    }
}

fn natural(x: &Json) -> Option<u64> {
    match x {
        Json::Int(i) => i.as_u64(),
        _ => None,
    }
}

fn word(x: &Json) -> Option<u32> {
    u32::try_from(natural(x)?).ok()
}
fn words(xs: &[Json]) -> Option<Vec<u32>> {
    xs.iter().map(word).collect()
}

fn name(x: &Json) -> Option<NameNode> {
    let [p, s] = array(x)? else { return None };
    let p = word(p)?;
    Some(match s {
        Json::Str(s) => NameNode::Str { p, s: s.clone() },
        _ => NameNode::Num { p, n: natural(s)? },
    })
}

fn level(x: &Json) -> Option<LevelNode> {
    Some(match words(array(x)?)?.as_slice() {
        &[1, a] => LevelNode::Succ(a),
        &[2, a, b] => LevelNode::Max(a, b),
        &[3, a, b] => LevelNode::IMax(a, b),
        &[4, n] => LevelNode::Param(n),
        _ => return None,
    })
}

fn expr(x: &Json) -> Option<ExprNode> {
    let (tag, tail) = array(x)?.split_first()?;
    Some(match (word(tag)?, tail) {
        (0, [i]) => ExprNode::BVar(word(i)?),
        (1, [u]) => ExprNode::Sort(word(u)?),
        (2, [n, ls @ ..]) => ExprNode::Const {
            name: word(n)?,
            ls: words(ls)?,
        },
        (3, [f, a]) => ExprNode::App {
            fn_idx: word(f)?,
            arg_idx: word(a)?,
        },
        (4, [b, t, e]) => ExprNode::Lam {
            name: 0,
            bi: BinderInfo::from_u32(word(b)?)?,
            ty: word(t)?,
            body: word(e)?,
        },
        (5, [b, t, e]) => ExprNode::Forall {
            name: 0,
            bi: BinderInfo::from_u32(word(b)?)?,
            ty: word(t)?,
            body: word(e)?,
        },
        (6, [nd, t, v, e]) => ExprNode::Let {
            name: 0,
            non_dep: match word(nd)? {
                0 => false,
                1 => true,
                _ => return None,
            },
            ty: word(t)?,
            val: word(v)?,
            body: word(e)?,
        },
        (7, [Json::Str(s)]) => ExprNode::LitNat(s.clone()),
        (8, [Json::Str(s)]) => ExprNode::LitStr(s.clone()),
        (9, [n, i, s]) => ExprNode::Proj {
            sname: word(n)?,
            idx: word(i)?,
            s: word(s)?,
        },
        _ => return None,
    })
}

fn decl(x: &Json) -> Option<DeclNode> {
    let [tag, n, t, v, h, k, ps @ ..] = array(x)? else {
        return None;
    };
    let name = word(n)?;
    let ty = word(t)?;
    let val = word(v)?;
    let lparams = words(ps)?;
    Some(match (word(tag)?, word(h)?, word(k)?) {
        (1, kind, height) => DeclNode::Def {
            name,
            lparams,
            ty,
            val,
            hints: RedHints::from_parts(kind, height)?,
            safety: DeclSafety::Safe,
        },
        (2, 0, 0) => DeclNode::Thm {
            name,
            lparams,
            ty,
            val,
        },
        _ => return None,
    })
}

pub fn decode(x: &Json) -> Option<IrDoc> {
    let [ns, ls, es, ds] = array(x)? else {
        return None;
    };
    let [Json::Null, ns @ ..] = array(ns)? else {
        return None;
    };
    let [Json::Null, ls @ ..] = array(ls)? else {
        return None;
    };
    let mut names = vec![NameNode::Anon];
    let mut levels = vec![LevelNode::Zero];
    for n in ns {
        names.push(name(n)?);
    }
    for l in ls {
        levels.push(level(l)?);
    }
    let exprs = array(es)?.iter().map(expr).collect::<Option<Vec<_>>>()?;
    let decls = array(ds)?.iter().map(decl).collect::<Option<Vec<_>>>()?;
    Some(IrDoc {
        names,
        levels,
        exprs,
        decls,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::protocol::parse;
    #[test]
    fn malformed_packets_decline() {
        for packet in [
            "null",
            "[]",
            "[[],[null],[],[]]",
            "[[null],[null],[[10,0]],[]]",
            "[[null],[null],[[0,4294967296]],[]]",
            "[[null],[null],[[4,99,0,0]],[]]",
            "[[null],[null],[[6,2,0,0,0]],[]]",
            "[[null],[null],[],[[0,1,0,0,0,0]]]",
        ] {
            let input = parse(&format!("{{\"wire\":{packet}}}")).unwrap();
            assert!(decode(&input["wire"]).is_none());
        }
    }
}

pub fn templates(data: Option<Json>) -> Vec<(String, IrDoc)> {
    let Some(Json::Array(items)) = data else {
        return vec![];
    };
    items
        .iter()
        .filter_map(|entry| {
            let [Json::Str(label), packet] = array(entry)? else {
                return None;
            };
            Some((label.clone(), decode(packet)?))
        })
        .collect()
}

#[allow(dead_code)]
pub fn patch(packet: &Json, initial: &std::collections::HashMap<String, IrDoc>) -> Option<IrDoc> {
    let [Json::Str(site), ns, ls, es, ds] = array(packet)? else {
        return None;
    };
    let mut doc = initial.get(site)?.clone();
    for n in array(ns)? {
        doc.names.push(name(n)?);
    }
    for l in array(ls)? {
        doc.levels.push(level(l)?);
    }
    for e in array(es)? {
        doc.exprs.push(expr(e)?);
    }
    doc.decls = array(ds)?.iter().map(decl).collect::<Option<Vec<_>>>()?;
    Some(doc)
}

pub fn patch_fast(packet: &Json) -> Option<(&str, lamb_olean_fast::FastPatch)> {
    let [Json::Str(site), ns, ls, es, ds] = array(packet)? else {
        return None;
    };
    let names = array(ns)?.iter().map(name).collect::<Option<Vec<_>>>()?;
    let levels = array(ls)?.iter().map(level).collect::<Option<Vec<_>>>()?;
    let exprs = array(es)?.iter().map(expr).collect::<Option<Vec<_>>>()?;
    let decls = array(ds)?.iter().map(decl).collect::<Option<Vec<_>>>()?;
    Some((
        site.as_str(),
        lamb_olean_fast::FastPatch {
            names,
            levels,
            exprs,
            decls,
        },
    ))
}
