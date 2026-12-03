import sys,time
import numpy as np
T=int(sys.argv[1]); W=int(sys.argv[2]); P=120
rows=[1]
mask=(1<<W)-1
nb=(W+7)//8
buf=np.zeros((P,W,nb),dtype=np.uint8)   # ring buffer of packed rows
last=np.zeros((W,W),dtype=np.int32)     # last t with h[t]!=h[t-P]
def pack(rows):
    a=np.zeros((W,nb),dtype=np.uint8)
    for y in range(min(W,len(rows))):
        v=rows[y]&mask
        if v: a[y]=np.frombuffer(v.to_bytes(nb,'little'),dtype=np.uint8)
    return a
t0=time.time()
buf[0]=pack(rows)
for t in range(T):
    n=len(rows)
    rows.append(0); rows.append(0)
    new=[0]*(n+1)
    for y in range(n+1):
        c=rows[y]; u=rows[y+1]; d=rows[y-1] if y>0 else rows[1]
        r=c>>1; l=(c<<1)|((c>>1)&1)
        a=u^d; b=u&d; c2=l^r; d2=l&r
        new[y]=((a^c2)&~b&~d2)|(b&d2)|(c&~(u|d|l|r))
    rows=new
    tt=t+1
    cur=pack(rows)
    if tt>=P:
        diff=np.unpackbits(cur^buf[tt%P],axis=1,bitorder='little')[:,:W]
        last[diff.astype(bool)]=tt
    buf[tt%P]=cur
print('time',time.time()-t0)
np.save('last_%d_%d.npy'%(T,W),last)
np.save('final_%d_%d.npy'%(T,W),np.unpackbits(cur,axis=1,bitorder='little')[:,:W])
