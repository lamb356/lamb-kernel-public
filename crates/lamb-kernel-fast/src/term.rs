//! An expression is a code pointer plus a substitution. A binder adds one
//! immutable frame. De Bruijn indices refer to those frames, local ids index
//! immutable types and optional let values. No local id is reused before all
//! associated memo keys are retired.
use crate::cache::{hash, Memo,Unary};
use crate::env::*;
use crate::plan::Entry;
use crate::primitives::SENTINEL;
use crate::universe::Universe;
use crate::{Checked,ErrorKind};

const DYNAMIC:u32 = 1<<31;
pub(crate) const SHIFT:u32 = 27;
pub(crate) const OPEN:u32 = 1<<26;
pub(crate) const ULEV:u32 = 1<<25;
pub(crate) const MASK:u32 = (1<<25)-1;
pub(crate) const LOCAL:u8 = 11;
pub(crate) const EMPTY:Term = Term {code:0,ctx:0};
const MAX_WORK:u32 = 8_000_000;
// Index caps are checked before growth. Indices fit in a u16, including
// a distinct sentinel for a universe frame. The limits cover the entire
// per-worker heap, including capacity left unused by vector growth.
const MAX_FRAMES:usize = 58*1024;
const MAX_BLOCKS:usize = 42*1024;
const MAX_LOCALS:usize = 12*1024;
const MAX_PAIRS:usize = 16*1024;
const MAX_LEVEL_ARGS:usize = 2048;
const MAX_PROJECTIONS:usize = 1024;
const MAX_INTS:usize = 1024;
const BASE:u16 = u16::MAX;
pub(crate) const UNIVERSE_WORDS:usize=1<<14;
pub(crate) const WORKER_BYTES:usize=2<<20;
const _:()=assert!(MAX_FRAMES<BASE as usize);

#[derive(Default,Clone,Copy,Debug,Eq,PartialEq)]
pub(crate) struct Term {
    code:u32,
    pub ctx:u32,
}

impl Term {
    #[inline]
    pub fn kind(self) -> u8 {((self.code >> SHIFT)&15) as u8}
    #[inline]
    pub fn index(self) -> u32 {self.code & MASK}
    #[inline]
    pub fn dynamic(self) -> bool {self.code&DYNAMIC!=0}
    #[inline]
    pub fn bits(self) -> u64 {self.code as u64 | ((self.ctx as u64)<<32)}
    #[inline]
    pub fn operand(key:u64)->Self {Self{code:key as u32,ctx:(key>>32) as u16 as u32}}
    #[inline]
    fn value(kind:u8,idx:u32,ctx:u32) -> Self {
        Self {code:DYNAMIC | ((kind as u32)<<SHIFT) | idx,ctx}
    }
    #[inline]
    pub fn nat(v:u32) -> Self {Self::value(NAT,0,v)}
    #[inline]
    pub fn sort(l:u32) -> Self {Self::value(SORT,0,l)}
    #[inline]
    pub fn constant(slot:u32) -> Self {Self::value(CONST,slot,0)}
    #[inline]
    pub fn inferred_pi(self) -> Self {
        debug_assert!(self.kind()==LAM);
        Self::value(PI,self.index(),self.ctx)
    }
}

#[derive(Default,Clone,Copy)]
struct Frame {
    arg:Term,
    parent:u16,
    levels:u16,
    jump:u16,
    span:u8,
    width:u8,
}
const _:()=assert!(std::mem::size_of::<Frame>()==16);

#[derive(Clone,Copy)]
pub(crate) struct Local {pub ty:Term,pub val:Term}

#[derive(Clone,Copy)]
struct Projection {name:u32,field:u32,subject:Term}

// An obligation returns a verdict, so it cannot leak any of the temporary
// substitution frames used to check it into its caller's terms.
#[derive(Clone,Copy)]
pub(crate) struct Mark {
    frames:usize,blocks:usize,locals:usize,levels:usize,apps:usize,projections:usize,ints:usize,
}

impl Mark {
    #[inline]
    fn alive(self,t:Term) -> bool {
        let i=t.ctx as usize;
        if !t.dynamic() {return i<self.frames;}
        match t.kind() {
            APP=>i<self.apps,
            PI=>i<self.frames,
            PROJ=>i<self.projections,
            BIG=>i<self.ints,
            LOCAL=>i<self.locals,
            _=>true,
        }
    }
}

#[derive(Clone,Copy)]
#[repr(C,align(64))]
struct AliasSet {
    tags:u64,
    entries:[u64;7],
}
const _:()=assert!(std::mem::size_of::<AliasSet>()==64);
const EMPTY_ALIAS:AliasSet=AliasSet{tags:0,entries:[0;7]};

pub(crate) struct Eval<'a> {
    pub env:&'a SharedEnv,
    pub univ:Universe<'a>,
    frames:Vec<Frame>,
    skew:Vec<(u16,u16)>,
    blocks:Vec<Term>,
    bind_index:Box<[u32]>,
    pair_index:Box<[u32]>,
    inst_index:Box<[u32]>,
    aliases:Box<[AliasSet]>,
    generation:u32,
    alias_gen:u16,
    pub bound:Term,
    binders:Memo,
    locals:Vec<Local>,
    level_args:Vec<u32>,
    pairs:Vec<(Term,Term)>,
    projections:Vec<Projection>,
    large:Vec<u128>,
    inst:Unary,
    pub infer_memo:Unary,
    pub checked:Unary,
    pub whnf_memo:Unary,
    pub eq_memo:crate::cache::Equality,
    pub visited:u64,
    pub substitutions:u64,
    charge_cache:Box<[(u32,u32)]>,
    charge_visited:Box<[u64]>,
    charge_work:Box<[(u32,u16)]>,
    charge_gen:u32,
    pub row:u32,
    pub no_nat_add_unfold:bool,
    var_cache: Box<[std::cell::Cell<(u64, Term)>]>,
    var_shift:u8,
    fuel:u32,
    pub peak:usize,
    #[cfg(feature="trace")] pub hist:Option<Vec<[u32;5]>>,
    #[cfg(feature="trace")] pub stats:[u64;18],
}

pub(crate) struct EvalScratch {
    frames: Vec<Frame>,
    skew: Vec<(u16, u16)>,
    blocks: Vec<Term>,
    bind_index: Box<[u32]>,
    pair_index: Box<[u32]>,
    inst_index: Box<[u32]>,
    aliases: Box<[AliasSet]>,
    generation: u32,
    alias_gen: u16,
    binders: Memo,
    locals: Vec<Local>,
    level_args: Vec<u32>,
    pairs: Vec<(Term, Term)>,
    projections: Vec<Projection>,
    large: Vec<u128>,
    inst: Unary,
    infer_memo: Unary,
    checked: Unary,
    whnf_memo: Unary,
    eq_memo: crate::cache::Equality,
    charge_cache: Box<[(u32, u32)]>,
    charge_visited: Box<[u64]>,
    charge_work: Box<[(u32, u16)]>,
    charge_gen: u32,
    var_cache: Box<[std::cell::Cell<(u64, Term)>]>,
}

impl Default for EvalScratch {
    fn default() -> Self {
        Self {
            frames: Vec::new(),
            skew: Vec::new(),
            blocks: Vec::new(),
            bind_index: Box::new([]),
            pair_index: Box::new([]),
            inst_index: Box::new([]),
            aliases: Box::new([]),
            generation: 0,
            alias_gen: 1,
            binders: Memo::new(0),
            locals: Vec::new(),
            level_args: Vec::new(),
            pairs: Vec::new(),
            projections: Vec::new(),
            large: Vec::new(),
            inst: Unary::new(0),
            infer_memo: Unary::new(0),
            checked: Unary::new(0),
            whnf_memo: Unary::new(0),
            eq_memo: crate::cache::Equality::new(0),
            charge_cache: Box::new([]),
            charge_visited: Box::new([]),
            charge_work: Box::new([]),
            charge_gen: 0,
            var_cache: Box::new([]),
        }
    }
}

impl<'a> Eval<'a> {
    #[cfg(test)]
    pub fn new(env:&'a SharedEnv, buf:&'a mut [u32]) -> Checked<Self> {
        Self::with_scratch(env, buf, EvalScratch::default())
    }

    pub fn with_scratch(env:&'a SharedEnv, buf:&'a mut [u32], mut s: EvalScratch) -> Checked<Self> {
        let p=env.nodes.len().next_power_of_two().ilog2().saturating_sub(3).clamp(5,11);
        let large=env.nodes.len()>32768;
        let pm_inf=if large {10} else {p};
        let pm_whnf=if large {10} else {p};
        let peq=if large {12} else {p};
        let p_inst=p.min(8);
        let alias_pow=if large {p.saturating_sub(1)} else {p.saturating_sub(2)};
        let (vc_len,var_shift)=if large {(1024,22)} else {(512,23)};
        if buf.len()>UNIVERSE_WORDS || env.levels.len()>UNIVERSE_WORDS {return Err(ErrorKind::ArenaOom);}
        let cap=|n:usize| if env.nodes.len()>4096 {n.min(2048)} else {16};
        s.frames.clear();
        if s.frames.capacity()<cap(MAX_FRAMES) {s.frames.reserve(cap(MAX_FRAMES));}
        s.frames.push(Frame::default());
        s.skew.clear();
        if s.skew.capacity()<cap(MAX_FRAMES) {s.skew.reserve(cap(MAX_FRAMES));}
        s.skew.push((0,0));
        s.blocks.clear();
        s.locals.clear();
        if s.locals.capacity()<cap(MAX_LOCALS) {s.locals.reserve(cap(MAX_LOCALS));}
        s.level_args.clear();
        s.pairs.clear();
        if s.pairs.capacity()<cap(MAX_PAIRS) {s.pairs.reserve(cap(MAX_PAIRS));}
        s.projections.clear();
        s.large.clear();

        let bi_len = 2usize << p;
        let pi_len = 1usize << p;
        let ii_len = 1usize << p.min(10);
        let al_len = 1usize << alias_pow;
        if s.bind_index.len() != bi_len { s.bind_index = vec![0; bi_len].into_boxed_slice(); }
        if s.pair_index.len() != pi_len { s.pair_index = vec![0; pi_len].into_boxed_slice(); }
        if s.inst_index.len() != ii_len { s.inst_index = vec![0; ii_len].into_boxed_slice(); }
        if s.aliases.len() != al_len { s.aliases = vec![EMPTY_ALIAS; al_len].into_boxed_slice(); s.alias_gen = 1; }
        let p9 = p.min(9);
        if s.binders.words() != (1usize << p9) * 16 { s.binders = Memo::new(p9); } else { s.binders.counts = Default::default(); }
        if s.inst.words() != (1usize << p_inst.saturating_sub(1)) * 16 { s.inst = Unary::new(p_inst); } else { s.inst.counts = Default::default(); }
        if s.infer_memo.words() != (1usize << pm_inf.saturating_sub(1)) * 16 { s.infer_memo = Unary::new(pm_inf); } else { s.infer_memo.counts = Default::default(); }
        if s.checked.words() != (1usize << p9.saturating_sub(1)) * 16 { s.checked = Unary::new(p9); } else { s.checked.counts = Default::default(); }
        if s.whnf_memo.words() != (1usize << pm_whnf.saturating_sub(1)) * 16 { s.whnf_memo = Unary::new(pm_whnf); } else { s.whnf_memo.counts = Default::default(); }
        if s.eq_memo.words() != (1usize << peq.saturating_sub(1)) * 16 { s.eq_memo = crate::cache::Equality::new(peq); } else { s.eq_memo.counts = Default::default(); }
        if s.charge_cache.len() != 1024 { s.charge_cache = vec![(SENTINEL, 0); 1024].into_boxed_slice(); }
        else { s.charge_cache.fill((SENTINEL, 0)); }
        if s.charge_visited.len() != 1024 { s.charge_visited = vec![0; 1024].into_boxed_slice(); s.charge_gen = 0; }
        if s.charge_work.len() != 1024 { s.charge_work = vec![(0, 0); 1024].into_boxed_slice(); }
        if s.var_cache.len() != vc_len {
            s.var_cache = vec![std::cell::Cell::new((0, EMPTY)); vc_len].into_boxed_slice();
        }
        if s.generation >= u32::MAX - 4096 {
            s.var_cache.fill(std::cell::Cell::new((0, EMPTY)));
            s.generation = 0;
        }
        let eval=Self {env, univ:Universe::new(buf,env)?,frames:s.frames,skew:s.skew,blocks:s.blocks,
            locals:s.locals,level_args:s.level_args,pairs:s.pairs,projections:s.projections,large:s.large,
            bind_index:s.bind_index,pair_index:s.pair_index,inst_index:s.inst_index,
            aliases:s.aliases,generation:s.generation,alias_gen:s.alias_gen,bound:EMPTY,
            binders:s.binders,inst:s.inst,
            infer_memo:s.infer_memo,checked:s.checked,whnf_memo:s.whnf_memo,eq_memo:s.eq_memo,
            visited:0,substitutions:0,charge_cache:s.charge_cache,
            charge_visited:s.charge_visited,charge_work:s.charge_work,charge_gen:s.charge_gen,
            row:0,no_nat_add_unfold:false,var_cache:s.var_cache,var_shift,fuel:MAX_WORK,peak:0,#[cfg(feature="trace")] hist:std::env::var_os("LAMB_HIST").map(|_|vec![[0;5];env.nodes.len()]),#[cfg(feature="trace")] stats:[0;18]};
        let bytes=16*(MAX_FRAMES+MAX_LOCALS+MAX_PAIRS+MAX_PROJECTIONS+MAX_INTS)
            +8*MAX_BLOCKS+4*(MAX_LEVEL_ARGS+2*UNIVERSE_WORDS+eval.table_words());
        let worker_cap=if env.nodes.len()>4096 {4<<20} else {WORKER_BYTES};
        if bytes>worker_cap {return Err(ErrorKind::ArenaOom);}
        Ok(eval)
    }

    pub(crate) fn into_scratch(mut self) -> EvalScratch {
        if self.frames.capacity() > 16384 {
            self.frames = Vec::new();
            self.skew = Vec::new();
        }
        if self.pairs.capacity() > 8192 {
            self.pairs = Vec::new();
        }
        if self.locals.capacity() > 4096 {
            self.locals = Vec::new();
        }
        EvalScratch {
            frames: self.frames,
            skew: self.skew,
            blocks: self.blocks,
            bind_index: self.bind_index,
            pair_index: self.pair_index,
            inst_index: self.inst_index,
            aliases: self.aliases,
            generation: self.generation,
            alias_gen: self.alias_gen,
            binders: self.binders,
            locals: self.locals,
            level_args: self.level_args,
            pairs: self.pairs,
            projections: self.projections,
            large: self.large,
            inst: self.inst,
            infer_memo: self.infer_memo,
            checked: self.checked,
            whnf_memo: self.whnf_memo,
            eq_memo: self.eq_memo,
            charge_cache: self.charge_cache,
            charge_visited: self.charge_visited,
            charge_work: self.charge_work,
            charge_gen: self.charge_gen,
            var_cache: self.var_cache,
        }
    }
    pub fn start(&mut self,row:u32,first:bool) -> Checked<()> {
        self.row=row;
        self.no_nat_add_unfold=false;
        self.substitutions=0;
        #[cfg(feature="trace")] if let Some(v)=&mut self.hist {v.fill([0;5]);}
        #[cfg(feature="trace")] {self.stats=[0;18];}
        self.fuel=MAX_WORK;
        if !first && self.pressure()<12000
            && self.level_args.len()<1024
            && self.projections.len()<512
            && self.large.len()<512
        {
            debug_assert!(self.bound==EMPTY);
            return Ok(());
        }
        self.univ.reset()?;
        self.invalidate()?;
        // A raw index from a previous group could happen to point to an
        // equal frame allocated by beta_block, which bypasses interning.
        // Even a sound accidental hit would make counters queue-dependent.
        self.bind_index.fill(0);
        self.pair_index.fill(0);
        self.inst_index.fill(0);
        self.bound=EMPTY;
        self.frames.truncate(1);
        self.skew.truncate(1);
        self.blocks.clear();
        self.locals.clear();
        self.level_args.clear();
        self.pairs.clear();
        self.projections.clear();
        self.large.clear();
        Ok(())
    }
    #[inline]
    fn invalidate(&mut self) -> Checked<()> {
        self.inst.reset();
        self.generation=self.generation.checked_add(1).ok_or(ErrorKind::Other)?;
        self.alias_gen=self.alias_gen.wrapping_add(1);
        if self.alias_gen==0 {
            self.aliases.fill(EMPTY_ALIAS);
            self.alias_gen=1;
        }
        self.binders.reset();
        self.infer_memo.reset();
        self.checked.reset();
        self.eq_memo.reset();
        self.whnf_memo.reset();
        Ok(())
    }
    #[inline]
    pub fn charge(&mut self,body:u32) {
        if body&OPEN==0 {return;}
        let id=body&MASK;
        let n=self.env.meta(id).charge;
        let count=if n>=128 {self.open_nodes(id,n)} else {n};
        self.substitutions+=u64::from(count);
    }

    // Count open compound nodes once at each binder depth. The scalar
    // substitution cache is itself a DAG walk. A conflicting tag here can
    // increase the estimate, never eliminate a different pair.
    #[inline(never)]
    fn open_nodes(&mut self,id:u32,raw:u32)->u32 {
        let slot=(id as usize)&(self.charge_cache.len()-1);
        if self.charge_cache[slot].0==id {return self.charge_cache[slot].1;}
        self.charge_gen+=1;
        if self.charge_gen>=(1<<24) {
            self.charge_visited.fill(0);
            self.charge_gen=1;
        }
        let gen_bits=u64::from(self.charge_gen)<<40;
        let visited=&mut *self.charge_visited;
        let work=&mut *self.charge_work;
        let vmask=visited.len()-1;
        let wlimit=work.len()-3;
        work[0]=(id,0);
        let mut count=0u32;
        let mut len=1;
        while len!=0 {
            len-=1;
            let (i,d)=work[len];
            let n=self.env.node(i);
            if n.loose<=d {continue;}
            debug_assert!(i<(1<<25) && d<(1<<15));
            let key=u64::from(i)|(u64::from(d)<<25)|gen_bits;
            let line=&mut visited[((i as usize).wrapping_mul(3799)^(d as usize)*101)&vmask];
            if *line==key {continue;}
            *line=key;
            count+=1;
            if count>=16384 || len>wlimit {count=raw;break;}
            let mut push=|code:u32,depth:u16| {
                if code&OPEN!=0 {work[len]=(code&MASK,depth);len+=1;}
            };
            match n.tag {
                LAM|PI=>{push(n.a,d);push(n.b,d+1);}
                APP=>{push(n.a,d);push(n.b,d);}
                LET=>{push(n.a,d);push(n.b,d);push(n.c,d+1);}
                PROJ=>push(n.c,d),
                _=>{}
            }
        }
        self.charge_cache[slot]=(id,count);
        count
    }

    #[inline]
    pub fn mark(&self) -> Mark {
        Mark {frames:self.frames.len(),blocks:self.blocks.len(),locals:self.locals.len(),levels:self.level_args.len(),apps:self.pairs.len(),projections:self.projections.len(),ints:self.large.len()}
    }
    #[inline]
    pub fn pressure(&self)->usize {self.frames.len()+self.blocks.len()/2+self.pairs.len()+self.locals.len()}

    #[inline]
    pub fn release(&mut self,m:Mark) -> Checked<()> {
        let p=self.pressure();
        let base=m.frames+m.blocks/2+m.apps+m.locals;
        if p>=28000 && p>base+6000 {
            return self.rewind(m);
        }
        if self.frames.len()>=MAX_FRAMES-12*1024
            || self.blocks.len()>=MAX_BLOCKS-8*1024
            || self.locals.len()>=MAX_LOCALS-2048
            || self.pairs.len()>=MAX_PAIRS-2048
            || self.level_args.len()>=MAX_LEVEL_ARGS-512
            || self.projections.len()>=MAX_PROJECTIONS-256
            || self.large.len()>=MAX_INTS-256
        {
            return self.release_cap(m);
        }
        Ok(())
    }
    #[cold]
    fn release_cap(&mut self,m:Mark) -> Checked<()> {
        // Rewind only when the specific resource near its cap grew significantly.
        if (self.frames.len()>=MAX_FRAMES-12*1024 && self.frames.len()>m.frames+2048)
            || (self.blocks.len()>=MAX_BLOCKS-8*1024 && self.blocks.len()>m.blocks+2048)
            || (self.locals.len()>=MAX_LOCALS-2048 && self.locals.len()>m.locals+512)
            || (self.pairs.len()>=MAX_PAIRS-2048 && self.pairs.len()>m.apps+512)
            || (self.level_args.len()>=MAX_LEVEL_ARGS-512 && self.level_args.len()>m.levels+128)
            || (self.projections.len()>=MAX_PROJECTIONS-256 && self.projections.len()>m.projections+64)
            || (self.large.len()>=MAX_INTS-256 && self.large.len()>m.ints+64)
        {
            return self.rewind(m);
        }
        Ok(())
    }
    #[cold]
    fn rewind(&mut self,m:Mark) -> Checked<()> {
        self.measure();
        if m.frames==1 && m.blocks==0 && m.locals==0 && m.levels==0 && m.apps==0 && m.projections==0 && m.ints==0 {
            let _=self.invalidate();
            self.bind_index.fill(0);
            self.pair_index.fill(0);
            self.inst_index.fill(0);
            self.var_cache.fill(std::cell::Cell::new((0,EMPTY)));
            self.frames.truncate(1);
            self.skew.truncate(1);
            self.blocks.clear();
            self.locals.clear();
            self.level_args.clear();
            self.pairs.clear();
            self.projections.clear();
            self.large.clear();
            return Ok(());
        }
        self.inst.reset();
        self.binders.retain(|t|m.alive(t));
        self.infer_memo.retain(|t|m.alive(t));
        self.whnf_memo.retain(|t|m.alive(t));
        self.eq_memo.retain(|t|m.alive(t));
        self.checked.retain(|t|m.alive(t));
        let gen=u64::from(self.alias_gen);
        for set in &mut self.aliases {
            for (i,e) in set.entries.iter_mut().enumerate() {
                if *e>>48==gen && !m.alive(Term::operand(*e)) {
                    *e=0;
                    set.tags &= !(0xffu64<<(i*8));
                }
            }
        }
        // Frames < m.frames and their ancestor chains & blocks are strictly immutable,
        // so only retire cached lookups whose frame index is >= m.frames.
        let cur_gen=self.generation;
        let limit=m.frames as u32;
        for c in &self.var_cache {
            let (k,_)=c.get();
            if (k>>32) as u32==cur_gen && ((k as u32)>>16)>=limit {c.set((0,EMPTY));}
        }
        self.frames.truncate(m.frames);
        self.skew.truncate(m.frames);
        self.blocks.truncate(m.blocks);
        self.locals.truncate(m.locals);
        self.level_args.truncate(m.levels);
        self.pairs.truncate(m.apps);
        self.projections.truncate(m.projections);
        self.large.truncate(m.ints);
        Ok(())
    }
    #[cfg(feature="trace")]
    pub fn desc(&self,t:Term,d:u16) -> String {
        if d==0 && !t.dynamic() {return format!("@{}:{}",t.index(),t.ctx);}
        let one=d.saturating_sub(1);
        match t.kind() {
            CONST=>format!("c{}",self.env.entry(self.slot(t)).name),
            LOCAL=>format!("x{}",t.ctx),
            NAT=>format!("n{}",t.ctx),
            APP if d>=1=>{
                let s=self.spine(t).unwrap();
                let args=(0..s.len().min(5)).map(|i|self.desc(s.arg(i),one)).collect::<Vec<_>>().join(" ");
                format!("({} {} {})",self.desc(s.head,one),s.len(),args)
            }
            PROJ if d>=1=>{let (a,b,s)=self.projection(t);format!("p{a}.{b}{}",self.desc(s,one))}
            _=>format!("{}@{}:{}",t.kind(),t.index(),t.ctx),
        }
    }
    #[cfg(feature="trace")]
    pub fn diag(&self) -> String {
        if let Some(v)=&self.hist {
            for i in 0..5 {
                let mut counts:Vec<_>=v.iter().enumerate().filter_map(|(j,w)| (w[i]!=0).then_some((w[i],j))).collect();
                counts.sort_unstable_by(|a,b|b.cmp(a));
                eprintln!("HIST {i} distinct={} top={:?}",counts.len(),&counts[..counts.len().min(8)]);
            }
        }
        format!("d={} steps={} infer={} check={} eq={} rec={} beta={} proofs={} prop={} delta={} f={} l={} app={} proj={} lv={} ev={:?} checkcache={:?}",self.stats[0],MAX_WORK-self.fuel,self.stats[1],self.stats[2],self.stats[3],self.stats[4],self.stats[5],self.stats[6],self.stats[7],self.stats[8],self.frames.len(),self.locals.len(),self.pairs.len(),self.projections.len(),self.level_args.len(),&self.stats[9..],self.infer_memo.counts)
    }
    pub fn integer(&mut self,x:u128) -> Checked<Term> {
        if let Ok(n)=u32::try_from(x) {return Ok(Term::nat(n));}
        let i=self.large.len();
        if i>=MAX_INTS {return Err(ErrorKind::ArenaOom);}
        self.large.push(x);
        Ok(Term::value(BIG,0,i as u32))
    }
    pub fn number(&self,t:Term) -> Checked<u128> {
        if t.kind()==NAT {return Ok(t.ctx as u128);}
        if t.dynamic() {return Ok(self.large[t.ctx as usize]);}
        self.env.strings[self.node(t).a as usize].parse().map_err(|_|ErrorKind::Other)
    }
    pub fn watermark(&self) -> (u32,u32) {
        (self.frames.len() as u32,self.pairs.len() as u32)
    }
    pub fn measure(&mut self) {
        let used=self.frames.len()*4+self.blocks.len()*2+self.locals.len()*4+self.pairs.len()*4+self.projections.len()*4+self.large.len()*4+self.level_args.len();
        #[cfg(feature="trace")]
        if used>self.peak && used>40000 {
            eprintln!("PEAK {} {} {} {} {} {} {} {} {} {}",self.row,used,self.univ.peak(),self.frames.len(),self.blocks.len(),self.locals.len(),self.level_args.len(),self.pairs.len(),self.projections.len(),self.large.len());
        }
        self.peak=self.peak.max(used);
    }
    pub fn words(&self) -> usize {
        self.peak+self.univ.peak()+self.table_words()
    }
    fn table_words(&self) -> usize {
        self.var_cache.len()*4
            +self.charge_cache.len()*2
            +self.charge_visited.len()*2
            +self.charge_work.len()*2
            +self.pair_index.len()
            +self.inst_index.len()
            +self.bind_index.len()
            +self.aliases.len()*16
            +self.binders.words()
            +self.inst.words()
            +self.infer_memo.words()
            +self.checked.words()
            +self.whnf_memo.words()
            +self.eq_memo.words()
    }

    #[inline]
    pub fn step(&mut self,depth:u16) -> Checked<()> {
        #[cfg(feature="trace")] {self.stats[0]=self.stats[0].max(u64::from(depth));}
        #[cfg(feature="trace")]
        if self.fuel==MAX_WORK-100000 && std::env::var_os("LAMB_DETAIL").is_some() {
            eprintln!("STACK {} {}",self.row,std::backtrace::Backtrace::force_capture());
        }
        if depth>256 || self.fuel==0 {
            #[cfg(feature="trace")]
            if std::env::var_os("LAMB_BACK").is_some() {eprintln!("TRACE {} {} {} {}",self.row,self.fuel,depth,std::backtrace::Backtrace::force_capture());}
            return Err(ErrorKind::StackOverflow);
        }
        self.fuel-=1;
        Ok(())
    }

    #[inline]
    pub fn node(&self,t:Term) -> Node {self.env.node(t.index())}
    #[inline]
    pub fn local(&self,t:Term) -> Local {self.locals[t.ctx as usize]}
    #[inline]
    pub fn open_binder(&mut self,ty:Term,l:u32,r:u32) -> Checked<Term> {
        let uses=|id:u32| id==0 || (id&OPEN!=0 && self.env.meta(id).free&1!=0);
        if !uses(l) && !uses(r) {return Ok(EMPTY);}
        self.fresh(ty,EMPTY)
    }
    #[inline]
    pub fn fresh(&mut self,ty:Term,val:Term) -> Checked<Term> {
        if self.locals.len()>=MAX_LOCALS {return Err(ErrorKind::ArenaOom);}
        let ty=self.canonical(ty);
        let t=Term::value(LOCAL,0,self.locals.len() as u32);
        if val==EMPTY {
            let key=self.bound;
            self.bound=Term::nat(self.bound.ctx+1);
            if let Some(v)=self.binders.get(key,ty) {return Ok(v);}
            self.binders.put(key,ty,t);
        }
        if self.locals.len()==4096 && self.locals.capacity()<MAX_LOCALS {self.locals.reserve_exact(MAX_LOCALS-4096);}
        self.locals.push(Local{ty,val});
        Ok(t)
    }

    #[inline(always)]
    pub fn close(&self,id:u32,mut ctx:u32) -> Term {
        if id<1<<SHIFT {return self.var(ctx,id);}
        if id>>SHIFT==NAT as u32 {return Term::nat(self.env.node(id).a);}
        if id&OPEN==0 {ctx=if id&ULEV!=0 {u32::from(self.frames[ctx as usize].levels)} else {0};}
        Term {code:id,ctx}
    }

    #[inline(never)]
    fn var(&self,ctx:u32,i:u32) -> Term {
        let f=self.frames[ctx as usize];
        if f.width==0 {
            let sp=u32::from(f.span);
            if i<sp {return self.frames[(ctx-i) as usize].arg;}
            if sp==0 {return EMPTY;}
            let i2=i-sp;
            let j=self.frames[f.jump as usize];
            if j.width==0 {
                if i2<u32::from(j.span) {return self.frames[(f.jump as u32-i2) as usize].arg;}
                if j.span==0 {return EMPTY;}
            }
        } else if f.parent==BASE {
            return EMPTY;
        } else if f.span==0 && i<u32::from(f.width) {
            return self.blocks[f.arg.ctx as usize+i as usize];
        }
        self.var_slow(ctx,i)
    }
    #[inline(never)]
    fn var_slow(&self,ctx:u32,i:u32) -> Term {
        if i<1<<16 {
            let orig_key=(ctx<<16)|i;
            let key=u64::from(orig_key)|(u64::from(self.generation)<<32);
            let slot=(orig_key.wrapping_mul(0x9e3779b1)>>self.var_shift) as usize;
            let (k,v)=self.var_cache[slot].get();
            if k==key {return v;}
            let v=self.var_walk_uncached(ctx,i);
            self.var_cache[slot].set((key,v));
            return v;
        }
        self.var_walk_uncached(ctx,i)
    }
    #[inline(never)]
    fn var_walk_uncached(&self,mut ctx:u32,mut i:u32) -> Term {
        let frames=&self.frames;
        let skew=&self.skew[..frames.len()];
        loop {
            let idx=ctx as usize;
            let f=frames[idx];
            let width=u32::from(f.width);
            if width!=0 {
                if f.parent==BASE {break EMPTY;}
                if i<width {
                    let base=f.arg.ctx as usize;
                    if f.span==0 {break self.blocks[base+i as usize];}
                    let live=self.blocks[base].bits();
                    let bit=1u64<<i;
                    if live&bit==0 {break EMPTY;}
                    break self.blocks[base+1+(live&(bit-1)).count_ones() as usize];
                }
                i-=width;
                ctx=u32::from(f.parent);
            } else {
                let sp=u32::from(f.span);
                if i<sp {break frames[idx-i as usize].arg;}
                if sp==0 {break EMPTY;}
                let (sk,st)=skew[idx];
                let su=u32::from(st);
                let take=su>sp && i>=su;
                let step=if take {su} else {sp};
                let next=if take {sk} else {f.jump};
                i-=step;
                ctx=u32::from(next);
            }
        }
    }

    #[inline(always)]
    pub fn canonical(&mut self,t:Term) -> Term {
        if t.ctx==0 || t.dynamic() || (t.code & OPEN)==0 {return t;}
        self.canonical_slow(t)
    }
    #[inline(never)]
    fn canonical_slow(&mut self,t:Term) -> Term {
        debug_assert!(t.ctx<1<<16);
        let tm=self.env.meta(t.index());
        let mask=tm.free;
        if mask==0 || mask==u64::MAX {return t;}
        let has_lv=(t.code & ULEV)!=0;
        let f=self.frames[t.ctx as usize];
        let lv=if has_lv {u32::from(f.levels)} else {0};
        let tz=mask.trailing_zeros();
        let single=mask&(mask-1)==0;
        let arg=if tz==0 && f.width==0 {f.arg} else {self.var(t.ctx,tz)};
        let h=hash(Term {code:tm.shape,ctx:lv},arg);
        let idx=((h>>32) as usize)&(self.aliases.len()-1);
        let tag=((h>>24) as u8).max(1);
        let gen=u64::from(self.alias_gen);
        let gen8=gen&255;
        let target=t.bits()|(gen<<48);
        let mut tags=self.aliases[idx].tags;
        if (tags>>56)!=gen8 {
            tags=gen8<<56;
        } else {
            let x=(tags&0x00ff_ffff_ffff_ffff) ^ u64::from(tag).wrapping_mul(0x0101_0101_0101_0101);
            let mut matches=x.wrapping_sub(0x0101_0101_0101_0101) & !x & 0x0080_8080_8080_8080;
            while matches!=0 {
                let i=(matches.trailing_zeros()>>3) as usize;
                matches&=matches-1;
                let entry=self.aliases[idx].entries[i];
                if entry==target {return t;}
                if entry>>48==gen {
                    let other=Term::operand(entry);
                    let ok=if single && other.code==t.code {
                        let of=self.frames[other.ctx as usize];
                        (!has_lv || u32::from(of.levels)==lv)
                            && (if tz==0 && of.width==0 {of.arg} else {self.var(other.ctx,tz)})==arg
                    } else {
                        self.same_closure(t,other)
                    };
                    if ok {
                        #[cfg(feature="trace")] {self.stats[17]+=1;}
                        return other;
                    }
                }
            }
        }
        let empty=tags.wrapping_sub(0x0101_0101_0101_0101) & !tags & 0x0080_8080_8080_8080;
        let evict=(((h>>56) as u32*7)>>8) as usize;
        let tz_empty=(empty.trailing_zeros()>>3) as usize;
        let way=if empty!=0 {tz_empty} else {evict};
        let set=&mut self.aliases[idx];
        set.entries[way]=target;
        let shift=way*8;
        set.tags=(tags & !(0xffu64<<shift)) | (u64::from(tag)<<shift);
        t
    }
    #[inline(always)]
    pub fn same_closure(&self,a:Term,b:Term) -> bool {
        if a==b {return true;}
        if (a.code ^ b.code) >= (1<<SHIFT) {return false;}
        if a.code==b.code && (a.code & (DYNAMIC | OPEN | ULEV))==0 {return true;}
        self.same_closure_slow(a,b)
    }
    #[inline(never)]
    fn same_closure_slow(&self,a:Term,b:Term) -> bool {
        if a.dynamic() && a.kind()!=PI {return false;}
        if a.code==b.code && (a.code & (DYNAMIC | OPEN))==0 {
            return self.frames[a.ctx as usize].levels==self.frames[b.ctx as usize].levels;
        }
        let ma=self.env.meta(a.index());
        let (mut mask,other)=if a.code!=b.code {
            let mb=self.env.meta(b.index());
            if ma.shape!=mb.shape || ma.free==u64::MAX {return false;}
            (ma.free,mb.free)
        } else {
            if ma.free==u64::MAX {return false;}
            (ma.free,ma.free)
        };
        let (mut x,mut y)=(a.ctx,b.ctx);
        let mut other=other;
        let has_lv=if a.dynamic() {self.node(a).levels()} else {(a.code & ULEV)!=0};
        if has_lv && self.frames[x as usize].levels!=self.frames[y as usize].levels {return false;}
        if mask==other {
            if mask==0 {return true;}
            if (mask&(mask-1))==0 {
                let tz=mask.trailing_zeros();
                return self.var(x,tz)==self.var(y,tz);
            }
            while mask!=0 && x!=y {
                let l=self.frames[x as usize];
                let r=self.frames[y as usize];
                if (l.width|r.width)!=0 {break;}
                if mask&1!=0 {
                    if l.arg!=r.arg {return false;}
                    mask>>=1;
                    if mask==0 {return true;}
                    x=u32::from(l.parent);
                    y=u32::from(r.parent);
                } else {
                    let s=l.span.min(r.span);
                    if s>1 {
                        let skip=mask.trailing_zeros().min(u32::from(s)-1);
                        x-=skip;
                        y-=skip;
                        mask>>=skip;
                    } else {
                        x=u32::from(l.parent);
                        y=u32::from(r.parent);
                        mask>>=1;
                    }
                }
            }
            if x==y {return true;}
            other=mask;
        }
        while mask!=0 {
            if self.var(x,mask.trailing_zeros())!=self.var(y,other.trailing_zeros()) {return false;}
            mask&=mask-1;
            other&=other-1;
        }
        true
    }
    #[cold]
    #[inline(never)]
    fn reserve_frames(&mut self) {
        if self.frames.capacity()<MAX_FRAMES {
            self.frames.reserve_exact(MAX_FRAMES-self.frames.len());
            self.skew.reserve_exact(MAX_FRAMES-self.skew.len());
        }
    }
    #[inline]
    pub fn enter(&mut self,body:u32,mut ctx:u32,arg:Term) -> Checked<Term> {
        if body<1<<SHIFT {return Ok(if body==0 {arg} else {self.var(ctx,body-1)});}
        if body&OPEN==0 {return Ok(self.close(body,ctx));}
        let m=self.env.meta(body);
        // A frame for an unused inner binder still supplies the index
        // shift. Its argument is unobservable, so keep all such frames
        // identical even when the discarded branch is large.
        let arg=if m.free&1==0 {EMPTY} else {self.canonical(arg)};
        if m.free==1 {ctx=if body&ULEV!=0 {u32::from(self.frames[ctx as usize].levels)} else {0};}
        let frames_len=self.frames.len() as u32;
        let h=hash(arg,Term::nat(ctx));
        let key=(h>>32) as usize & (self.bind_index.len()-1);
        let tag=(h as u32)&0xffff_0000;
        let entry=self.bind_index[key];
        let prior=entry&0xffff;
        if (entry^tag)<0x1_0000 && prior!=0 && prior<frames_len {
            let f=self.frames[prior as usize];
            if f.width==0 && u32::from(f.parent)==ctx && f.arg==arg {return Ok(self.close(body,prior));}
        }
        let next=self.frames.len();
        if next>=MAX_FRAMES {return Err(ErrorKind::ArenaOom);}
        let p=self.frames[ctx as usize];
        // Every member of a contiguous run is addressed directly. The
        // jump is the environment immediately preceding the whole run.
        let (jump,span)=if ctx as usize+1==next && p.width==0 && p.span<255 {
            (p.jump,p.span+1)
        } else {(ctx as u16,1)};
        if self.frames.len()==32768 {self.reserve_frames();}
        let skip=if p.width==0 && ctx!=0 {
            let (j1,s1)=self.skew[ctx as usize];
            if s1!=0 && s1<16384 {
                let (j2,s2)=self.skew[j1 as usize];
                if s1==s2 && self.frames[j1 as usize].width==0 {(j2,1+2*s1)} else {(ctx as u16,1)}
            } else {(ctx as u16,1)}
        } else {(ctx as u16,1)};
        self.frames.push(Frame {parent:ctx as u16,levels:p.levels,arg,jump,span,width:0});
        self.skew.push(skip);
        self.bind_index[key]=tag|next as u32;
        Ok(self.close(body,next as u32))
    }

    /// Consume a consecutive sequence of lambda binders in one step.
    /// Only the final body's free-variable set is observable. Erased
    /// domains cannot make an earlier argument live on the reduction path.
    #[inline]
    pub fn beta_block(&mut self,f:Term,count:usize,arg:impl Fn(usize)->Term) -> Checked<(Term,usize)> {
        let mut body=self.node(f).b;
        let mut k=1;
        while k<count && body>>SHIFT==LAM as u32 && k<63 {
            body=self.env.node(body).b;
            k+=1;
        }
        if k==1 {self.charge(body);return self.enter(body,f.ctx,arg(0)).map(|v|(v,k));}
        Ok((self.bind_block(body,f.ctx,k,arg)?,k))
    }

    #[inline(never)]
    pub fn bind_block(&mut self,body:u32,parent:u32,k:usize,arg:impl Fn(usize)->Term) -> Checked<Term> {
        debug_assert!((1..64).contains(&k));
        self.charge(body);
        if body<1<<SHIFT {
            let j=body as usize;
            return Ok(if j<k {arg(k-j-1)} else {self.var(parent,(j-k) as u32)});
        }
        if body&OPEN==0 {return Ok(self.close(body,parent));}
        let m=self.env.meta(body);
        let loose=if m.free==u64::MAX {64} else {(64-m.free.leading_zeros()) as usize};
        let ctx=if loose>k {parent} else if body&ULEV!=0 {u32::from(self.frames[parent as usize].levels)} else {0};
        let levels=self.frames[ctx as usize].levels;
        let mask=m.free;
        let start=self.blocks.len();
        let len=k.min(loose);
        let next=self.frames.len();
        if next>=MAX_FRAMES {return Err(ErrorKind::ArenaOom);}
        // A sparse environment stores a live mask followed by the values
        // in ascending variable order. Rank selects the right value.
        let mut live=mask&((1u64<<len)-1);
        let compressed=1+live.count_ones() as usize;
        let sparse=compressed<len && len>=5;
        let count=if sparse {compressed} else {len};
        if start+count>MAX_BLOCKS {return Err(ErrorKind::ArenaOom);}
        if start+count>32768 && self.blocks.capacity()<MAX_BLOCKS {
            self.blocks.reserve_exact(MAX_BLOCKS-start);
        }
        if sparse {
            self.blocks.push(Term{code:live as u32,ctx:(live>>32) as u32});
            while live!=0 {
                let i=live.trailing_zeros() as usize;
                self.blocks.push(arg(k-1-i));
                live&=live-1;
            }
        } else {
            for i in 0..len {
                let x=if mask&(1<<i)==0 {EMPTY} else {arg(k-1-i)};
                self.blocks.push(x);
            }
        }
        if self.frames.len()==32768 {self.reserve_frames();}
        self.frames.push(Frame{parent:ctx as u16,levels,arg:Term::nat(start as u32),width:len as u8,span:u8::from(sparse),jump:0});
        self.skew.push((0,0));
        Ok(self.close(body,next as u32))
    }

    #[inline]
    pub fn app(&mut self,f:Term,x:Term) -> Checked<Term> {
        let key=(hash(f,x)>>32) as usize & (self.pair_index.len()-1);
        let old=self.pair_index[key];
        if self.pairs.get(old as usize)==Some(&(f,x)) {return Ok(Term::value(APP,0,old));}
        self.pair_index[key]=self.pairs.len() as u32;
        if self.pairs.len()>=MAX_PAIRS {return Err(ErrorKind::ArenaOom);}
        let t=Term::value(APP,0,self.pairs.len() as u32);
        self.pairs.push((f,x));
        Ok(t)
    }
    #[inline(always)]
    pub fn levels_of(&self,ctx:u32) -> u32 {u32::from(self.frames[ctx as usize].levels)}
    #[inline(always)]
    pub fn pair(&self,t:Term) -> (Term,Term) {
        if t.dynamic() {return self.pairs[t.ctx as usize];}
        let n=self.node(t);
        (self.close(n.a,t.ctx),self.close(n.b,t.ctx))
    }
    #[inline]
    pub fn project(&mut self,name:u32,field:u32,subject:Term) -> Checked<Term> {
        if self.projections.len()>=MAX_PROJECTIONS {return Err(ErrorKind::ArenaOom);}
        let t=Term::value(PROJ,0,self.projections.len() as u32);
        self.projections.push(Projection{name,field,subject});
        Ok(t)
    }
    #[inline]
    pub fn projection(&self,t:Term) -> (u32,u32,Term) {
        if t.dynamic() {
            let p=self.projections[t.ctx as usize];
            return (p.name,p.field,p.subject);
        }
        let n=self.node(t);
        (n.a,n.b,self.close(n.c,t.ctx))
    }
    #[inline]
    pub fn slot(&self,t:Term) -> u32 {
        if t.dynamic() {t.index()} else {self.node(t).a}
    }
    #[inline]
    pub fn visible(&self,id:u32) -> bool {id!=0 && self.env.entry(id).row<self.row}
    #[inline]
    pub fn level(&mut self,raw:u32,ctx:u32) -> Checked<u32> {
        let base=u32::from(self.frames[ctx as usize].levels);
        if base==0 {return Ok(self.univ.raw(raw));}
        let info=self.frames[base as usize].arg;
        let entry=self.env.entry(info.code);
        let start=info.ctx as usize;
        self.univ.subst(self.env,raw,entry,&self.level_args[start..start+entry.arity() as usize])
    }
    #[inline]
    pub fn sort_level(&mut self,t:Term) -> Checked<u32> {
        if t.dynamic() {Ok(t.ctx)} else {self.level(self.node(t).a,t.ctx)}
    }

    // A universe frame is the root of its own chain. It has no term
    // binders. Its payload identifies the parameters and the evaluated
    // argument vector, so substituting an outer level is simultaneous.
    pub fn instance(&mut self,t:Term) -> Checked<u32> {
        if t.dynamic() {return Ok(t.ctx);}
        if let Some(r)=self.inst.get(t,false) {return Ok(r.ctx);}
        let n=self.node(t);
        if n.c!=self.env.entry(n.a).arity() {return Err(ErrorKind::LevelParamArity);}
        let e=self.env.entry(n.a);
        let names=&self.env.params[e.params as usize..(e.params+n.c) as usize];
        let first=self.level_args.len();
        let idx=self.frames.len() as u32;
        if first+n.c as usize>MAX_LEVEL_ARGS || idx as usize>=MAX_FRAMES {return Err(ErrorKind::ArenaOom);}
        let mut identity=true;
        for i in 0..n.c {
            let raw=self.env.lists[(n.b+i) as usize];
            let value=self.level(raw,t.ctx)?;
            identity=identity && self.univ.is_param(value,names[i as usize])?;
            self.level_args.push(value);
        }
        if identity {
            self.level_args.truncate(first);
            self.inst.put(t,false,Term::nat(0));
            return Ok(0);
        }
        let key=(hash(Term::nat(names[0]),Term::nat(self.level_args[first]))>>32) as usize & (self.inst_index.len()-1);
        let old=self.inst_index[key];
        if let Some(frame)=self.frames.get(old as usize) {
            let j=frame.arg.ctx as usize;
            if frame.parent==BASE {
                let prior=self.env.entry(frame.arg.code);
                if prior.arity()==n.c && self.env.params[prior.params as usize..(prior.params+n.c) as usize]==*names
                    && self.level_args[j..j+n.c as usize]==self.level_args[first..] {
                self.level_args.truncate(first);
                self.inst.put(t,false,Term::nat(old));
                return Ok(old);
                }
            }
        }
        self.inst_index[key]=idx;
        if self.frames.len()==32768 {self.reserve_frames();}
        self.frames.push(Frame {parent:BASE,levels:idx as u16,arg:Term{code:n.a,ctx:first as u32},width:255,span:0,jump:0});
        self.skew.push((0,0));
        self.inst.put(t,false,Term::nat(idx));
        Ok(idx)
    }
    #[inline]
    pub fn inst_entry(&mut self,t:Term) -> Checked<(Entry,u32)> {
        let entry=self.env.entry(self.slot(t));
        let ctx=self.instance(t)?;
        Ok((entry,ctx))
    }
    #[inline]
    pub fn same_const(&mut self,a:Term,b:Term) -> Checked<bool> {
        if a==b {return Ok(true);}
        let id=self.slot(a);
        if id!=self.slot(b) {return Ok(false);}
        let ac=self.instance(a)?;
        let bc=self.instance(b)?;
        if ac==bc {return Ok(true);}
        if ac==0 || bc==0 {
            let na=self.node(a);
            let nb=self.node(b);
            for i in 0..na.c {
                let x=self.level(self.env.lists[(na.b+i) as usize],a.ctx)?;
                let y=self.level(self.env.lists[(nb.b+i) as usize],b.ctx)?;
                if !self.univ.equal(x,y)? {return Ok(false);}
            }
            return Ok(true);
        }
        let ax=self.frames[ac as usize].arg.ctx as usize;
        let bx=self.frames[bc as usize].arg.ctx as usize;
        for i in 0..self.env.entry(id).arity() as usize {
            if !self.univ.equal(self.level_args[ax+i],self.level_args[bx+i])? {return Ok(false);}
        }
        Ok(true)
    }
}

// Resolve child references once. Variables carry the de Bruijn index,
// monomorphic constants carry a slot, and other references carry a DAG
// position with flags for term and level substitution. This pass runs
// strictly after name resolution, scope checks and template comparison.
impl SharedEnv {
    pub(crate) fn encode(&mut self) {
        fn encode_node(id:u32,n:Node)->u32 {
            if n.tag==VAR {return n.a;}
            if n.tag==CONST && n.c==0 {return Term::constant(n.a).code;}
            id | ((n.tag as u32)<<SHIFT) | if n.loose>0 {OPEN} else {0} | if n.levels() {ULEV} else {0}
        }
        self.compile_cases();
        for r in &mut self.rec {
            for rule in &mut r.rules {
                let k=r.prefix+rule.fields;
                if (1..64).contains(&k) {
                    // Only a syntactic lambda at every position licenses
                    // this direct contraction. Leave other rules generic.
                    let mut b=rule.rhs;
                    for _ in 0..k {
                        let n=self.nodes[b as usize].node;
                        if n.tag!=LAM {b=SENTINEL;break;}
                        b=n.b;
                    }
                    rule.body=b;
                }
            }
        }
        let n_nodes=self.nodes.len();
        let mut refs=Vec::with_capacity(n_nodes);
        for i in 0..n_nodes {
            let (prior,tail)=self.nodes.split_at_mut(i);
            let n=&mut tail[0].node;
            refs.push(encode_node(i as u32,*n));
            let tag=n.tag;
            if tag==APP {
                let fa=n.a;
                let f=prior[fa as usize].node;
                n.c=if f.tag==APP {f.c} else {refs[fa as usize]};
                n.a=refs[fa as usize];
                n.b=refs[n.b as usize];
            } else if matches!(tag,PI|LAM) {
                n.a=refs[n.a as usize];
                n.b=refs[n.b as usize];
            } else if tag==LET {
                n.a=refs[n.a as usize];
                n.b=refs[n.b as usize];
                n.c=refs[n.c as usize];
            } else if tag==PROJ {
                n.c=refs[n.c as usize];
            }
        }
        let code=|id:u32| refs[id as usize];
        for e in &mut self.entries[1..] {
            e.ty=code(e.ty);
            if matches!(e.kind(),crate::primitives::CONST_DEF|crate::primitives::CONST_THM|crate::primitives::CONST_OPAQUE) && e.value!=SENTINEL {e.value=code(e.value);}
        }
        for c in &mut self.cases {
            c.body=code(c.body);
            for b in &mut c.branches {
                b.body=code(b.body);
                if b.tail!=SENTINEL {b.tail=code(b.tail);}
            }
        }
        for r in &mut self.rec {
            if r.k_type!=SENTINEL {r.k_type=code(r.k_type);}
            for rule in &mut r.rules {
                if rule.body!=SENTINEL {rule.body=code(rule.body);}
                rule.rhs=code(rule.rhs);
            }
        }
    }
}

#[cfg(test)]
#[path = "term_tests.rs"]
mod tests;
