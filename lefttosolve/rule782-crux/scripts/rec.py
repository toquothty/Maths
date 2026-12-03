# record packed history of window [0,W)^2 for t in [T0,T1]
import sys,numpy as np
from sim import run
T0=int(sys.argv[1]); T1=int(sys.argv[2]); W=int(sys.argv[3])
h=run(T1,W,rec_from=T0)
np.save('seg_%d_%d_%d.npy'%(T0,T1,W),np.packbits(h,axis=2))
