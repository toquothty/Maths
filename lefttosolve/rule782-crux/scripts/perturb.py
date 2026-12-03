import sys,random,time
from simw import step
T0=int(sys.argv[1]); T1=int(sys.argv[2]); seed=int(sys.argv[3]); ntr=int(sys.argv[4])
rows=[1]
for t in range(T0): rows=step(rows)
base=[rows]
cur=rows
for t in range(T1): 
    cur=step(list(cur)); base.append(cur)
random.seed(seed)
def diffstats(a,b):
    # returns (count, min d, max d, minx..)
    cnt=0; mind=10**9; maxd=-1
    n=max(len(a),len(b))
    for y in range(n):
        va=a[y] if y<len(a) else 0; vb=b[y] if y<len(b) else 0
        x=va^vb
        if x:
            cnt+=bin(x).count('1')
            lo=(x&-x).bit_length()-1; hi=x.bit_length()-1
            mind=min(mind,lo+y); maxd=max(maxd,hi+y)
    return cnt,mind,maxd
for tr in range(ntr):
    while True:
        x=random.randint(20,400); y=random.randint(0,x)
        if 100<=x+y<=600: break
    p=list(base[0])
    p[y]^=(1<<x)
    if x!=y: p[x]^=(1<<y)
    res=[]
    for t in range(1,T1+1):
        p=step(p)
        if t in (1,2,4,8,16,32,64,128,256,512,768,1000,1500,2000) and t<=T1:
            res.append((t,)+diffstats(p,base[t]))
    print('flip',(x,y),'d0',x+y,' '.join('t%d:n=%d,[%d..%d]'%r for r in res)); sys.stdout.flush()
