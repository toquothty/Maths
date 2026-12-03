import sys,time
import numpy as np
# Rule 782 from a single seed; quadrant x>=0,y>=0 with reflection. rows[y] = int with bit x.
def run(T, W, rec_from=0):
    """simulate T steps; record window [0,W)x[0,W) for t in [rec_from, T]. returns uint8 array hist[t-rec_from, y, x]"""
    rows=[1]
    hist=np.zeros((T-rec_from+1,W,W),dtype=np.uint8)
    mask=(1<<W)-1
    def rec(t):
        if t<rec_from: return
        for y in range(min(W,len(rows))):
            v=rows[y]&mask
            if v:
                b=np.frombuffer(v.to_bytes((W+7)//8,'little'),dtype=np.uint8)
                hist[t-rec_from,y,:]=np.unpackbits(b,bitorder='little')[:W]
    rec(0)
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
        rec(t+1)
    return hist
if __name__=='__main__':
    T=int(sys.argv[1]); W=int(sys.argv[2]); out=sys.argv[3]
    t0=time.time(); h=run(T,W); print('time',time.time()-t0)
    np.save(out,np.packbits(h,axis=2)); print(h.shape)
