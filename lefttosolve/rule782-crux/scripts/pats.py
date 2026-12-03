import sys, numpy as np
from simw import step
def to_arr(rows,W):
    nb=(W+7)//8; m=(1<<W)-1
    a=np.zeros((W,W),dtype=np.uint8)
    for y in range(min(W,len(rows))):
        v=rows[y]&m
        if v: a[y]=np.unpackbits(np.frombuffer(v.to_bytes(nb,'little'),dtype=np.uint8),bitorder='little')[:W]
    return a
def pat_counts(a,k,mask=None):
    # k x k patterns as integers
    H,Wd=a.shape
    idx=np.zeros((H-k+1,Wd-k+1),dtype=np.int64)
    for i in range(k):
        for j in range(k):
            idx=idx*2+a[i:H-k+1+i,j:Wd-k+1+j]
    if mask is not None: idx=idx[mask[:H-k+1,:Wd-k+1]]
    return np.bincount(idx.ravel(),minlength=1<<(k*k))
W=900
rows=[1]
nat3=np.zeros(512,dtype=np.int64); nat2=np.zeros(16,dtype=np.int64)
yy,xx=np.mgrid[0:W,0:W]
for t in range(1,1201):
    rows=step(rows)
    if t>=300 and t%7==0:
        a=to_arr(rows,W)
        m=(xx+yy<=t-6)&(xx>=3)&(yy>=3)
        nat3+=pat_counts(a,3,m); nat2+=pat_counts(a,2,m)
print('natural: distinct 3x3 patterns seen:',(nat3>0).sum(),'of 512; 2x2:',(nat2>0).sum())
print('2x2 freq:',(nat2/nat2.sum()).round(4))
x,y=127,24
p=list(rows); p[y]^=(1<<x); p[x]^=(1<<y)
ch3=np.zeros(512,dtype=np.int64)
for t in range(1,1001):
    p=step(p)
    if t>=800 and t%7==0:
        a=to_arr(p,W)
        m=(xx+yy>=120)&(xx+yy<=260)&(yy<=xx)&(yy>=5)
        ch3+=pat_counts(a,3,m)
print('chaos region: distinct 3x3 patterns:',(ch3>0).sum())
np.save('nat3.npy',nat3); np.save('ch3.npy',ch3)
# density
print('natural density of ON (from 2x2 counts):', (nat2*np.array([bin(i).count('1') for i in range(16)])).sum()/(4*nat2.sum()))
missing=[i for i in range(512) if nat3[i]==0]
print('missing in natural:',len(missing))
for i in missing[:40]:
    b=format(i,'09b'); print(b[0:3],b[3:6],b[6:9],' chaos count',ch3[i])
