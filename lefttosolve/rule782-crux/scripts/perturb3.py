import sys,random
from simw import step
T0=int(sys.argv[1]); T1=int(sys.argv[2]); seed=int(sys.argv[3]); ntr=int(sys.argv[4])
rows=[1]
for t in range(T0): rows=step(rows)
# verify the alternation invariant at T0: cells with x+y+T0 even are unchanged by a step
nxt=step(list(rows))
viol=0
for y in range(len(rows)):
    d=rows[y]^nxt[y]
    while d:
        x=(d&-d).bit_length()-1
        if (x+y+T0)%2==0: viol+=1
        d&=d-1
print('alternation-invariant violations at T0:',viol)
base=[rows]; cur=rows
for t in range(T1):
    cur=step(list(cur)); base.append(cur)
def get(r,x,y):
    x=abs(x); y=abs(y)
    return (r[y]>>x)&1 if y<len(r) else 0
def diffstats(a,b):
    cnt=0; mind=10**9; maxd=-1
    for y in range(max(len(a),len(b))):
        x=(a[y] if y<len(a) else 0)^(b[y] if y<len(b) else 0)
        if x:
            cnt+=bin(x).count('1'); mind=min(mind,(x&-x).bit_length()-1+y); maxd=max(maxd,x.bit_length()-1+y)
    return cnt,mind,maxd
random.seed(seed)
done=0; spread=0
while done<ntr:
    x=random.randint(20,400); y=random.randint(1,x-1)
    if not (100<=x+y<=600): continue
    if (x+y+T0)%2!=0: continue          # stable class K_t
    if get(rows,x+1,y)+get(rows,x-1,y)+get(rows,x,y+1)+get(rows,x,y-1)!=0: continue   # s=0 -> flip is legal
    p=list(rows); p[y]^=(1<<x); p[x]^=(1<<y)
    res=[]
    for t in range(1,T1+1):
        p=step(p)
        if t in (4,16,64,256,T1): res.append((t,)+diffstats(p,base[t]))
    done+=1
    big=res[-1][1]>200
    spread+=big
    print('flip',(x,y),'was',get(rows,x,y),' '.join('t%d:n=%d,[%d..%d]'%r if r[1] else 't%d:n=0'%r[0] for r in res)); sys.stdout.flush()
print('spreading:',spread,'of',ntr)
