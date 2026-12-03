import sys, numpy as np
from simw import step
def to_arr(rows,W):
    nb=(W+7)//8; m=(1<<W)-1
    a=np.zeros((W,W),dtype=np.uint8)
    for y in range(min(W,len(rows))):
        v=rows[y]&m
        if v: a[y]=np.unpackbits(np.frombuffer(v.to_bytes(nb,'little'),dtype=np.uint8),bitorder='little')[:W]
    return a
W=700; k=3
rows=[1]
yy,xx=np.mgrid[0:W-k+1,0:W-k+1]
cnt=np.zeros((2,2,2,512),dtype=np.int64)   # [t%2][y%2][x%2][pattern], (x,y)=coords of the window's center
dens=np.zeros((2,4,4),dtype=np.float64); dn=0
for t in range(1,1001):
    rows=step(rows)
    if t>=200 and t%5 in (0,1):
        a=to_arr(rows,W)
        idx=np.zeros((W-k+1,W-k+1),dtype=np.int64)
        for i in range(k):
            for j in range(k):
                idx=idx*2+a[i:W-k+1+i,j:W-k+1+j]
        m=(xx+yy+2<=t-8)&(xx>=3)&(yy>=3)
        cx=(xx+1)%2; cy=(yy+1)%2
        for py in range(2):
            for px in range(2):
                mm=m&(cx==px)&(cy==py)
                cnt[t%2,py,px]+=np.bincount(idx[mm],minlength=512)
np.save('cnt_par.npy',cnt)
for tp in range(2):
    for py in range(2):
        for px in range(2):
            c=cnt[tp,py,px]
            print('t%%2=%d center (x%%2,y%%2)=(%d,%d): distinct 3x3 = %d ; ON density of center = %.3f'%(tp,px,py,(c>0).sum(), sum(c[i] for i in range(512) if (i>>4)&1)/c.sum()))
