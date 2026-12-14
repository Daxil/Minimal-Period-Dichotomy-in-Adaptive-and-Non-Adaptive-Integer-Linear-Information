"""Finite falsification tests using exact integer bucket extrema. No project imports."""
from itertools import product,combinations
def widths(rows,g,R):
 n=len(g);X=list(product(range(-R,R+1),repeat=n))
 def dot(a,b):return sum(i*j for i,j in zip(a,b))
 labels=[dot(x,g) for x in X]
 M=[[dot(x,a) for x in X] for a in rows]
 def split(i,S):
  d={}
  for k in S:d.setdefault(M[i][k],[]).append(k)
  return d.values()
 def width(S):return max(labels[k] for k in S)-min(labels[k] for k in S)
 def costs(i,S):return max(map(width,split(i,S)))
 ids=range(len(rows));allstates=range(len(X))
 A=min(max(min(costs(j,S) for j in ids) for S in split(i,allstates)) for i in ids)
 B=min(max(costs(j,S) for S in split(i,allstates)) for i in ids for j in ids)
 return B,A
for n in range(3):
 ncases=0
 for Q in combinations(product(range(3),repeat=n),min(3,3**n)):
  for g in product([-1,0,1],repeat=n):
   for r in range(4):
    a,b=widths(Q,g,r);assert a==b;ncases+=1
 print('n',n,'test cases',ncases)
for m in (2,4,6,8):
 Q=[(1,1,0),(1,0,1),(m-1,2*m,m+1)]
 for r in range(m+1):
  a,b=widths(Q,(1,0,0),r)
  assert a==m*(2*r//m)
  assert (b==2*r)==(r%m==0)
  if r==m//2:assert b==0
 print('m',m,'checked all R=0..m')
# Algebraic lifting identity for arbitrary counts in small full cube
n=0
for point in product(range(-1,2),repeat=11):
 groups=point[:1],point[1:5],point[5:8]
 cheap=[[x+t for x in group] for group,t in zip(groups,point[8:])]
 assert sum(point[:8])-sum(y-q[0] for q in cheap for y in q)==point[0]+4*point[1]+3*point[5]
 n+=1
print('binary lift identity',n)
