import numpy as np, sys
T0,T1,W=2000,2120,320
P=120
h=np.unpackbits(np.load('seg_%d_%d_%d.npy'%(T0,T1,W)),axis=2)[:,:,:W]
rng=np.random.default_rng(int(sys.argv[1]))
rho=int(sys.argv[2]); runs=int(sys.argv[3]); steps=int(sys.argv[4])
def rule(c,s): return ((s==1)|(s==4)|((s==0)&(c==1))).astype(np.uint8)
n=rho+2
yy,xx=np.mgrid[0:n,0:n]
ext=(np.maximum(xx,yy)>rho)
ever=np.zeros((n,n),dtype=bool)
for r in range(runs):
    a=h[0,:n,:n].copy()
    mode=r%3
    dens=[0.35,0.15,0.5][r%3]
    hold=rng.integers(1,40)
    for t in range(steps):
        tt=T0+t
        up=np.vstack([a[1:],a[-1:]]); dn=np.vstack([a[1:2],a[:-1]])
        rt=np.hstack([a[:,1:],a[:,-1:]]); lf=np.hstack([a[:,1:2],a[:,:-1]])
        new=rule(a,up+dn+lf+rt)
        can=ext&(((xx+yy+tt)%2)==1)
        if t%hold<2:
            rr=(rng.random((n,n))<dens).astype(np.uint8); rr=np.triu(rr)+np.triu(rr,1).T
            new=np.where(can,rr,np.where(ext,a,new))
        else:
            new=np.where(ext,a,new)
        a=new
        ever|=(a!=h[(t+1)%P,:n,:n])&~ext
print('rho',rho,'runs',runs,'steps',steps,' min disturbed radius',np.maximum(xx,yy)[ever].min() if ever.any() else None)
nom=h[0,:n,:n]
for y in range(rho,-1,-1):
    print('%3d '%y+''.join((('X' if nom[y,x] else 'x') if ever[y,x] else ('#' if nom[y,x] else '.')) if y<=x else ' ' for x in range(rho+1)))
np.save('ever_%d.npy'%rho,ever)
