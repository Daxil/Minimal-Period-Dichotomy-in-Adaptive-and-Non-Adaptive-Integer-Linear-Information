"""SymPy 1.14. Necessary affine equations suffice if matched by upper bounds."""
from itertools import permutations, product
from math import lcm
from sympy import Matrix, zeros
from sympy.matrices.normalforms import hermite_normal_form

def index(m,adaptive):
    rows=dict(A=(1,1,0),B=(1,0,1),C=(m-1,2*m,m+1))
    pairs=list(permutations(rows,2))
    E=zeros(36)
    for i in range(36): E[i,i]=1
    eq=[]; rhs=[]
    def add(a,b=0): eq.append(list(a)); rhs.append(b)
    def dot(q,i):
        return Matrix([rows[q]])*E[i:i+3,:]
    first={}
    for j,(q,r) in enumerate(pairs):
        i=6*j
        add(E[i,:],-1); add(E[i+3,:],1)
        for t in (q,r): add(dot(t,i)-dot(t,i+3))
        # At full x range, the primitive directions force z and sometimes y.
        z=1 if {q,r}=={'A','C'} else -1
        add(E[i+2,:],-z);add(E[i+5,:],z)
        if 'A' in (q,r): add(E[i+1,:],1);add(E[i+4,:],-1)
        if adaptive and q in first: add(dot(q,i)-first[q])
        first[q]=dot(q,i)
    H=hermite_normal_form(Matrix(eq))
    v=H.gauss_jordan_solve(Matrix(rhs))[0]
    return lcm(*(int(x.q) for x in v))

def example():
    X=list(product(range(-1,2),repeat=3))
    def f(p):
        x,y,z=p
        return dict(A=x+2*y+3*z,B=x+z,C=x+2*y)
    W={}
    for q,r in permutations('ABC',2):
        for a,b in product(X,repeat=2):
            u,v=f(a),f(b)
            if u[q]==v[q] and u[r]==v[r]:
                key=q,r,u[q]
                W[key]=max(W.get(key,0),b[0]-a[0])
    def values(q):return set(f(a)[q] for a in X)
    def choices(q):return set('ABC')-{q}
    for q,r in permutations('ABC',2):
        t=dict(A=1,B=0,C=1)[q]
        assert W[q,r,t]>=1
        print(q,r,t,W[q,r,t])
    assert min(max(W[q,r,t] for t in values(q)) for q,r in permutations('ABC',2))==2
    assert min(max(min(W[q,r,t] for r in choices(q)) for t in values(q)) for q in 'ABC')==1
    assert W['A','C',0]==0
example()
for k in [1,2,3,4,5,7,10,31,100,1000,10**10]:
    result=index(2*k,False),index(2*k,True)
    assert result==(k,2*k)
    print(k,result)
print('PASS')
