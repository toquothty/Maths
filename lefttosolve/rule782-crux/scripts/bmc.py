import numpy as np, sys, time, itertools
from pysat.solvers import Cadical153
T0,T1,W=2000,2120,320
P=120
h=np.unpackbits(np.load('seg_%d_%d_%d.npy'%(T0,T1,W)),axis=2)[:,:,:W]
rho=int(sys.argv[1]); K=int(sys.argv[2])
def can(x,y):
    a,b=abs(x),abs(y)
    return (a,b) if a>=b else (b,a)
DIRS=[(1,0),(-1,0),(0,1),(0,-1)]
cells=[(x,y) for x in range(0,rho+2) for y in range(0,x+1)]
idx={c:i for i,c in enumerate(cells)}
n=len(cells)
def var(t,c): return t*n+idx[c]+1
RULE=lambda c,s: (782>>(c+2*s))&1
sol=Cadical153()
nv=(K+1)*n
# time 0: nominal for interior; adversary layer free
for c in cells:
    if c[0]<=rho:
        v=var(0,c); sol.add_clause([v if h[0,c[1],c[0]] else -v])
ncl=0
for t in range(K):
    for c in cells:
        v0=var(t,c); v1=var(t+1,c)
        if (c[0]+c[1]+T0+t)%2==0:
            sol.add_clause([-v0,v1]); sol.add_clause([v0,-v1]); continue   # stable class: unchanged
        if c[0]>rho: continue                                             # adversary: free at its update steps
        nb=[can(c[0]+dx,c[1]+dy) for dx,dy in DIRS]
        uniq=list(dict.fromkeys(nb)); mult=[nb.count(u) for u in uniq]
        nvs=[var(t,u) for u in uniq]
        for cv in (0,1):
            for bits in itertools.product((0,1),repeat=len(uniq)):
                s=sum(m*b for m,b in zip(mult,bits))
                out=RULE(cv,s)
                cl=[(-v0 if cv else v0)]+[(-x if b else x) for x,b in zip(nvs,bits)]+[v1 if out else -v1]
                sol.add_clause(cl); ncl+=1
print('cells/step',n,'vars',nv,'rule clauses',ncl); sys.stdout.flush()
# targets: selector per radius r: sel_r -> OR over cells with x<=r, t<=K of diff
top=nv
def query(r,tmax=K):
    global top
    top+=1; sel=top
    lits=[-sel]
    for t in range(1,tmax+1):
        for c in cells:
            if c[0]<=r:
                v=var(t,c)
                lits.append(-v if h[t%P,c[1],c[0]] else v)
    sol.add_clause(lits)
    t0=time.time()
    res=sol.solve(assumptions=[sel])
    return res,time.time()-t0
lo=0; hi=rho
# find the smallest r such that disturbance within radius r is reachable within K steps
for r in [int(a) for a in sys.argv[3:]] if len(sys.argv)>3 else range(rho-2,-1,-4):
    res,dt=query(r)
    print('K',K,'target radius <=',r,':','REACHABLE' if res else 'unreachable','%.1fs'%dt); sys.stdout.flush()
    if not res: break
