import numpy as np,sys
T0,T1,W=2000,2120,320
P=120
h=np.unpackbits(np.load('seg_%d_%d_%d.npy'%(T0,T1,W)),axis=2)[:,:,:W].astype(np.int8)   # h[ph,y,x]
X=int(sys.argv[1]) if len(sys.argv)>1 else 200     # region: octant 0<=y<=x<=X  (shape option)
shape=sys.argv[2] if len(sys.argv)>2 else 'tri'
per_ok=(h[P]==h[0])
def canon(a,b):
    a=abs(a);b=abs(b)
    return (a,b) if a>=b else (b,a)
def inreg(x,y):
    if shape=='tri': return x<=X
    if shape=='diam': return x+y<=X
    return x<=X
cells=[(x,y) for x in range(0,W) for y in range(0,x+1) if inreg(x,y)]
R={c:bool(per_ok[c[1],c[0]]) for c in cells}
print('cells',len(cells),'nonperiodic',sum(1 for c in cells if not R[c]))
nbrs={}
for (x,y) in cells:
    d={}
    for (a,b) in ((x+1,y),(x-1,y),(x,y+1),(x,y-1)):
        k=canon(a,b); d[k]=d.get(k,0)+1
    nbrs[(x,y)]=d
rev={}
for c,d in nbrs.items():
    for k in d: rev.setdefault(k,[]).append(c)
bits=np.array([(782>>i)&1 for i in range(10)],dtype=np.int8)
def ok(c):
    x,y=c
    cur=h[0:P,y,x].astype(np.int64); tgt=h[1:P+1,y,x]
    k=np.zeros(P,dtype=np.int64); free=[]
    for nb,m in nbrs[c].items():
        if R.get(nb,False): k+=m*h[0:P,nb[1],nb[0]]
        else: free.append(m)
    sums={0}
    for m in free: sums|={s+m for s in sums}
    for o in sums:
        if (bits[cur+2*(k+o)]!=tgt).any(): return False
    return True
work=[c for c in cells if R[c]]
inwork=set(work)
removed=0
while work:
    c=work.pop(); inwork.discard(c)
    if not R[c]: continue
    if not ok(c):
        R[c]=False; removed+=1
        for d in rev.get(c,[]):
            if R.get(d,False) and d not in inwork: work.append(d); inwork.add(d)
print('survivors',sum(R.values()),'removed',removed)
print('(2,1) in R:',R.get((2,1)), ' origin',R.get((0,0)))
XX=min(X,100)
for y in range(min(XX,48),-1,-1):
    print('%3d '%y+''.join(('#' if R.get((x,y),False) else '.') if y<=x else ' ' for x in range(0,XX+1)))
