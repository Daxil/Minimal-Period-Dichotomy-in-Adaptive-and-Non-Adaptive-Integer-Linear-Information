from itertools import product
def direct(t,R,relu):
    vals={}
    def add(key,v):
        a,b=vals.get(key,(v,v))
        vals[key]=min(a,v),max(b,v)
    I=range(-R,R+1)
    for z,u,v in product(I,repeat=3):
        if relu:
            for w in I:
                f=min((t-1)*max(u,0),t*(t-1)*max(z,0))+min((t-1)*max(v,0),t*max(w-z,0))
                add(((z,w),0,u),f);add(((z,w),1,v),f)
        elif z>=0 and abs(u)<=t*z and (t-1)*abs(v)<=t*(R-z):
            add((z,0,u),u+v);add((z,1,v),u+v)
    B={}
    for (prefix,q,_),(a,b) in vals.items():
        B[prefix,q]=max(B.get((prefix,q),0),b-a)
    P={pr for pr,q in B}
    return min(max(B[p,q] for p in P) for q in (0,1)),max(min(B[p,q] for q in (0,1)) for p in P)
for t in range(2,8):
    for R in range(0,2*t+1):
        for relu in (False,True):
            s,a=direct(t,R,relu)
            r=R%t
            assert s==R*((t-1) if relu else 2)
            assert s-a==(min((t-1)*r,t-r) if relu else 2*(r!=0)),(t,R,s,a)
    print(t,'PASS')
