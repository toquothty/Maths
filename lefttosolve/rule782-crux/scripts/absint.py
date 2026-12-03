import numpy as np, sys, itertools, time, pickle
T0,T1,W=2000,2120,320
P=120
h=np.unpackbits(np.load('seg_%d_%d_%d.npy'%(T0,T1,W)),axis=2)[:,:,:W]   # h[ph,y,x]
rho=int(sys.argv[1])
NOADV=len(sys.argv)>2 and sys.argv[2]=='noadv'
def can(x,y):
    a,b=abs(x),abs(y)
    return (a,b) if a>=b else (b,a)
OFFS=[(dx,dy) for dy in (1,0,-1) for dx in (-1,0,1)]
DIRS=[(1,0),(-1,0),(0,1),(0,-1)]
RULE=[[int((782>>(c+2*s))&1) for s in range(5)] for c in range(2)]
def block(c): return [can(c[0]+dx,c[1]+dy) for dx,dy in OFFS]
def nbrs(q): return [can(q[0]+dx,q[1]+dy) for dx,dy in DIRS]
def interior_block(c): return all(q[0]<=rho for q in block(c))
centers=[(x,y) for x in range(0,rho) for y in range(0,x+1)]
centers=[c for c in centers if interior_block(c)]
cset=set(centers)
# nominal sets
S=[{c:set() for c in centers} for p in range(2)]
for ph in range(P):
    a=h[ph]
    for c in centers:
        idx=0
        for q in block(c): idx=idx*2+int(a[q[1],q[0]])
        S[ph%2][c].add(idx)
NOM=[{c:set(S[p][c]) for c in centers} for p in range(2)]
# precompute per (center, parity) structures
class Plan: pass
plans={}
def make_plan(c,p):
    pl=Plan()
    B=block(c)
    U=[q for q in set(B) if (q[0]+q[1]+p)%2==1]
    N=list(dict.fromkeys(B+[n for q in U for n in nbrs(q)]))
    pos={q:i for i,q in enumerate(N)}
    pl.N=N; pl.pos=pos; pl.B=[pos[q] for q in B]
    pl.extra=[i for i,q in enumerate(N) if q not in set(B)]
    # constraint blocks
    cons=[]
    seen=set()
    for dx in range(-2,3):
        for dy in range(-2,3):
            cc=can(c[0]+dx,c[1]+dy)
            if cc in seen or cc==c or cc not in cset: continue
            seen.add(cc)
            Bc=block(cc)
            sel=[(i,pos[q]) for i,q in enumerate(Bc) if q in pos]
            if len(sel)>=2: cons.append((cc,sel))
    pl.cons=cons
    # stability constraints for stable cells with all nbrs in N
    stab=[]
    for q in N:
        if (q[0]+q[1]+p)%2==0:
            nb=nbrs(q)
            if all(n in pos for n in nb): stab.append((pos[q],[pos[n] for n in nb]))
    pl.stab=stab
    # exterior cells: nominal per-parity value sets (only used with NOADV)
    pl.extfix=[]
    for q in N:
        if q[0]>rho:
            vals=set(int(h[ph,q[1],q[0]]) for ph in range(P) if ph%2==p)
            if len(vals)==1: pl.extfix.append((pos[q],vals.pop()))
    # update info for block cells
    upd=[]
    for i,q in enumerate(B):
        if (q[0]+q[1]+p)%2==1: upd.append((i,pos[q],[pos[n] for n in nbrs(q)]))
        else: upd.append((i,pos[q],None))
    pl.upd=upd
    return pl
for c in centers:
    for p in range(2): plans[(c,p)]=make_plan(c,p)
RULEA=np.array(RULE,dtype=np.uint8)
def image(c,p):
    pl=plans[(c,p)]
    pats=np.array(sorted(S[p][c]),dtype=np.int64)
    nN=len(pl.N); k=len(pl.extra)
    # assignments: rows = len(pats)*2^k, columns nN
    A=np.zeros((len(pats),nN),dtype=np.uint8)
    for i in range(9):
        A[:,pl.B[i]]=(pats>>(8-i))&1
    if k:
        ext=((np.arange(1<<k)[:,None]>>np.arange(k)[None,:])&1).astype(np.uint8)
        A=np.repeat(A,1<<k,axis=0)
        A[:,pl.extra]=np.tile(ext,(len(pats),1))
    ok=np.ones(len(A),dtype=bool)
    if NOADV:
        for (pc,v) in pl.extfix: ok&=(A[:,pc]==v)
    for (pc,ns) in pl.stab:
        s=A[:,ns].sum(axis=1)
        ok&=(RULEA[A[:,pc],s]==A[:,pc])
    A=A[ok]
    for (cc,sel) in pl.cons:
        if len(A)==0: break
        bits=[i for i,_ in sel]; cols=[j for _,j in sel]
        # projected allowed set
        allowed=set()
        for pat in S[p][cc]:
            v=0
            for i in bits: v=v*2+((pat>>(8-i))&1)
            allowed.add(v)
        if len(allowed)==(1<<len(bits)): continue
        v=np.zeros(len(A),dtype=np.int64)
        for j in cols: v=v*2+A[:,j]
        tab=np.zeros(1<<len(bits),dtype=bool); tab[list(allowed)]=True
        A=A[tab[v]]
    if len(A)==0: return set()
    out=np.zeros(len(A),dtype=np.int64)
    for (i,pc,ns) in pl.upd:
        if ns is None: val=A[:,pc]
        else: val=RULEA[A[:,pc],A[:,ns].sum(axis=1)]
        out=out*2+val
    return set(np.unique(out).tolist())
# dependency: center c at parity p affects images of centers within distance 2 at parity p
dep={c:[] for c in centers}
for c in centers:
    for p in range(2):
        for (cc,_) in plans[(c,p)].cons:
            if c not in dep[cc]: dep[cc].append(c)
work=set((c,p) for c in centers for p in range(2))
t0=time.time(); it=0
while work:
    it+=1
    c,p=work.pop()
    img=image(c,p)
    new=img-S[1-p][c]
    if new:
        S[1-p][c]|=new
        work.add((c,1-p))
        for d in dep[c]: work.add((d,1-p))
    if it%5000==0: print('iter',it,'work',len(work),'elapsed',round(time.time()-t0,1)); sys.stdout.flush()
print('converged after',it,'evaluations',round(time.time()-t0,1),'s')
pickle.dump((S,NOM,centers),open('absint_%d%s.pkl'%(rho,'_noadv' if NOADV else ''),'wb'))
# report: which centers kept nominal sets; and determinedness of center cell
def status(c):
    same=all(S[p][c]==NOM[p][c] for p in range(2))
    if same: return '.'
    # center value determined at both parities?
    cv=[{(pat>>4)&1 for pat in S[p][c]} for p in range(2)]
    ncv=[{(pat>>4)&1 for pat in NOM[p][c]} for p in range(2)]
    if all(cv[p]==ncv[p] for p in range(2)): return 'o'    # centre cell value-set unchanged, context grew
    return 'X'
for y in range(rho-1,-1,-1):
    print('%3d '%y+''.join(status((x,y)) if (x,y) in cset else ' ' for x in range(rho)))
c21=(2,1)
print('(2,1) centre values:',[{(pat>>4)&1 for pat in S[p][c21]} for p in range(2)], 'set sizes',[len(S[p][c21]) for p in range(2)],'nominal',[len(NOM[p][c21]) for p in range(2)])
