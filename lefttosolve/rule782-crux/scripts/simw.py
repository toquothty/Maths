import sys,time
import numpy as np
def step(rows):
    n=len(rows)
    rows.append(0); rows.append(0)
    new=[0]*(n+1)
    for y in range(n+1):
        c=rows[y]; u=rows[y+1]; d=rows[y-1] if y>0 else rows[1]
        r=c>>1; l=(c<<1)|((c>>1)&1)
        a=u^d; b=u&d; c2=l^r; d2=l&r
        new[y]=((a^c2)&~b&~d2)|(b&d2)|(c&~(u|d|l|r))
    return new
def runw(T, wins, rec_from=0):
    """wins: list of (x0,x1,y0,y1); returns list of arrays hist[t-rec_from, y-y0, x-x0]"""
    rows=[1]
    out=[np.zeros((T-rec_from+1,y1-y0,x1-x0),dtype=np.uint8) for (x0,x1,y0,y1) in wins]
    def rec(t):
        if t<rec_from: return
        for i,(x0,x1,y0,y1) in enumerate(wins):
            w=x1-x0; m=(1<<w)-1
            for y in range(y0,min(y1,len(rows))):
                v=(rows[y]>>x0)&m
                if v:
                    b=np.frombuffer(v.to_bytes((w+7)//8,'little'),dtype=np.uint8)
                    out[i][t-rec_from,y-y0,:]=np.unpackbits(b,bitorder='little')[:w]
    rec(0)
    for t in range(T):
        rows=step(rows); rec(t+1)
    return out
