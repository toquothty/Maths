import numpy as np, sys, time, itertools
from pysat.solvers import Cadical153
T0,T1,W=2000,2120,320
P=120
h=np.unpackbits(np.load('seg_%d_%d_%d.npy'%(T0,T1,W)),axis=2)[:,:,:W]
rho=int(sys.argv[1]); K=int(sys.argv[2]); r=int(sys.argv[3]); mode=sys.argv[4]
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
for c in cells:
    if c[0]<=rho or mode=='nominal':
        v=var(0,c); sol.add_clause([v if h[0,c[1],c[0]] else -v])
for t in range(K):
    for c in cells:
        v0=var(t,c); v1=var(t+1,c)
        if c[0]>rho and mode=='nominal':
            sol.add_clause([v1 if h[(t+1)%P,c[1],c[0]] else -v1]); continue
        if (c[0]+c[1]+T0+t)%2==0:
            sol.add_clause([-v0,v1]); sol.add_clause([v0,-v1]); continue
        if c[0]>rho: continue
        nb=[can(c[0]+dx,c[1]+dy) for dx,dy in DIRS]
        uniq=list(dict.fromkeys(nb)); mult=[nb.count(u) for u in uniq]
        nvs=[var(t,u) for u in uniq]
        for cv in (0,1):
            for bits in itertools.product((0,1),repeat=len(uniq)):
                s=sum(m*b for m,b in zip(mult,bits))
                out=RULE(cv,s)
                sol.add_clause([(-v0 if cv else v0)]+[(-x if b else x) for x,b in zip(nvs,bits)]+[v1 if out else -v1])
lits=[]
for t in range(1,K+1):
    for c in cells:
        if c[0]<=r:
            v=var(t,c); lits.append(-v if h[t%P,c[1],c[0]] else v)
sol.add_clause(lits)
res=sol.solve()
print('mode',mode,'rho',rho,'K',K,'target<=',r,'->','SAT' if res else 'UNSAT')
if res and mode!='nominal':
    m=sol.get_model(); val=lambda t,c: (1 if m[var(t,c)-1]>0 else 0) if var(t,c)-1<len(m) else 0
    # replay with an independent numpy simulation driven by the model's boundary values
    nn=rho+2
    a=h[0,:nn,:nn].copy()
    for c in cells:
        if c[0]>rho and (c[0]+c[1]+T0)%2==0: a[c[1],c[0]]=val(0,c); a[c[0],c[1]]=val(0,c)   # stable-class adversary cells; the others are unread at time 0 and stay nominal
    yy,xx=np.mgrid[0:nn,0:nn]; ext=np.maximum(xx,yy)>rho
    def rule(c,s): return ((s==1)|(s==4)|((s==0)&(c==1))).astype(np.uint8)
    best=rho+1; hit=None
    for t in range(K):
        up=np.vstack([a[1:],a[-1:]]); dn=np.vstack([a[1:2],a[:-1]])
        rt=np.hstack([a[:,1:],a[:,-1:]]); lf=np.hstack([a[:,1:2],a[:,:-1]])
        new=rule(a,up+dn+lf+rt)                     # plain synchronous rule in the interior
        b=a.copy()
        for c in cells:
            if c[0]>rho: b[c[1],c[0]]=val(t+1,c); b[c[0],c[1]]=val(t+1,c)
        a=np.where(ext,b,new)
        d=(a!=h[(t+1)%P,:nn,:nn])&~ext
        if d.any():
            mr=int(np.maximum(xx,yy)[d].min())
            if mr<best: best=mr; hit=t+1
    print('replay with synchronous rule: deepest disturbed radius',best,'first at step',hit,'; cell (2,1) final',int(a[1,2]))
    np.save('attack_%d_%d_%d.npy'%(rho,K,r),np.array([[val(t,c) for c in cells if c[0]>rho] for t in range(K+1)],dtype=np.uint8))
