//! Worker-local universe operations. Keep level equality, normalization and
//! imax splitting in the original scalar implementation.
use crate::env::SharedEnv;
use crate::primitives::{BumpArena, FlatStack, HashConsLevel, LevelView};
use crate::plan::Entry;
use crate::{level, Checked, ErrorKind};

pub(crate) struct Universe<'a> {
    arena:BumpArena<'a>,
    table:HashConsLevel,
    stack:FlatStack,
    params:u32,
    raw:Vec<u32>,
    base:u32,
}

impl<'a> Universe<'a> {
    pub fn new(buf:&'a mut [u32], env:&SharedEnv) -> Checked<Self> {
        let mut arena=BumpArena::new(buf);
        let mut table=HashConsLevel::new_in(&mut arena,1024)?;
        let stack=FlatStack::new_in(&mut arena,4096)?;
        let params=arena.alloc_perm_slice(&env.params)?;
        let mut raw=Vec::with_capacity(env.levels.len());
        for &level in &env.levels {
            let id=match level {
                LevelView::Zero => table.lvl_zero(),
                LevelView::Param(n) => table.mk_param(&mut arena,n)?,
                LevelView::Succ(a) => table.mk_succ(&mut arena,raw[a as usize])?,
                LevelView::Max(a,b) => table.mk_max_raw(&mut arena,raw[a as usize],raw[b as usize],false)?,
                LevelView::IMax(a,b) => table.mk_imax_raw(&mut arena,raw[a as usize],raw[b as usize],false)?,
            };
            raw.push(id);
        }
        let base=arena.pos();
        Ok(Self {arena,table,stack,params,raw,base})
    }
    // Keep the worker's level interner warm. Start each task at the same
    // watermark for a budget independent of which worker picked it up.
    pub fn reset(&mut self) -> Checked<()> {
        if self.arena.pos()!=self.base {
            self.table.reclaim_above(&mut self.arena,self.base)?;
            self.arena.truncate_perm(self.base);
        }
        Ok(())
    }
    #[inline]
    pub fn raw(&self,i:u32) -> u32 {self.raw[i as usize]}
    #[inline]
    pub fn zero(&self,l:u32) -> Checked<bool> {self.table.is_zero(&self.arena,l)}
    #[inline]
    pub fn is_param(&self,l:u32,n:u32) -> Checked<bool> {
        Ok(matches!(self.table.view(&self.arena,l)?,LevelView::Param(id) if id==n))
    }
    pub fn normalized_zero(&mut self,l:u32) -> Checked<bool> {
        let n=level::normalize(&mut self.arena,&mut self.table,&mut self.stack,l)?;
        self.zero(n)
    }
    pub fn succ(&mut self,l:u32) -> Checked<u32> {
        level::mk_norm_succ(&mut self.arena,&mut self.table,&mut self.stack,l)
    }
    #[inline]
    pub fn imax(&mut self,a:u32,b:u32) -> Checked<u32> {
        level::mk_norm_imax(&mut self.arena,&mut self.table,&mut self.stack,a,b)
    }
    #[inline]
    pub fn equal(&mut self,a:u32,b:u32) -> Checked<bool> {
        if a==b {return Ok(true);}
        level::level_eq(&mut self.arena,&mut self.table,&mut self.stack,a,b)
    }
    pub fn subst(&mut self, env:&SharedEnv, raw:u32, entry:Entry, args:&[u32]) -> Checked<u32> {
        let l=self.raw(raw);
        if !self.table.has_param(&self.arena,l)? {return Ok(l);}
        if let LevelView::Param(nm)=env.levels[raw as usize] {
            let start=entry.params as usize;
            if let Some(i)=env.params[start..start+args.len()].iter().position(|&n|n==nm) {
                return Ok(args[i]);
            }
            return Err(ErrorKind::UnknownLevelParam);
        }
        let mark=self.arena.mark();
        let len=entry.arity();
        let off=self.arena.alloc_scratch(len)?;
        self.arena.write_from(off,args)?;
        let out=level::subst_level_arena(&mut self.arena,&mut self.table,&mut self.stack,l,
                                         self.params+entry.params,len,off,len);
        self.arena.reset(mark);
        out
    }
    pub fn peak(&self) -> usize { self.arena.peak() as usize+self.raw.len() }
}
