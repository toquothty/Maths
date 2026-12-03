import sys
from simw import step
T0=1200; T1=1400
rows=[1]
for t in range(T0): rows=step(rows)
x,y=127,24
p=list(rows); p[y]^=(1<<x); p[x]^=(1<<y)
hist={}
for t in range(1,T1+1):
    p=step(p)
    if t in (T1-120,T1): hist[t]=list(p)
    if t in (400,520,800,920,1080,1200): hist[t]=list(p)
def act(a,b,lim=700):
    # count of differing cells by distance d bucket of 25, restricted to octant y<=x<lim
    import collections
    c=collections.Counter()
    for yy in range(min(len(a),lim)):
        v=(a[yy]^b[yy])>>yy   # x>=y
        xx=yy
        while v:
            low=(v&-v).bit_length()-1
            xx2=yy+low
            if xx2<lim: c[(xx2+yy)//25]+=1
            v&=v-1
    return c
for (ta,tb) in ((400,520),(800,920),(1080,1200),(1280,1400)):
    c=act(hist[ta],hist[tb])
    print('activity (period-120 violations) between t=%d and %d after flip, by d/25:'%(ta,tb))
    print(' '.join('%d:%d'%(k*25,c[k]) for k in sorted(c) if k*25<=1100))
