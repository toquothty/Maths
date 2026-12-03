import numpy as np, sys
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
def rule(c,s): return ((s==1)|(s==4)|((s==0)&(c==1))).astype(np.uint8)
def nsum(a): return np.roll(a,1,0)+np.roll(a,-1,0)+np.roll(a,1,1)+np.roll(a,-1,1)
N=256
yy,xx=np.mgrid[0:N,0:N]
par=(xx+yy)%2
for dens in (0.05,0.2,0.35,0.5,0.7):
    a=(rng.random((N,N))<dens).astype(np.uint8)
    # alternating update: step t updates cells with (x+y+t)%2==1  (others unchanged)
    acts=[]
    for t in range(4000):
        new=rule(a,nsum(a))
        m=(par+t)%2==1
        ch=(new!=a)&m
        a=np.where(m,new,a)
        if t in (10,50,100,200,400,800,1600,3999): acts.append((t,int(ch.sum())))
    # after settling: check synchronous == alternating (manifold)
    print('dens',dens,'changes per step:',acts,'final density %.3f'%a.mean())
