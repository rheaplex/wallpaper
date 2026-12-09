# Integer model of the 17 groups: elements (M,(t1,t2)), M=(a,b,c,d), doubled shifts.
import itertools, json
def mmul(X,Y):
    a,b,c,d=X; e,f,g,h=Y
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)
ONE=(1,0,0,1)
def amul(x,y):
    M,t=x; N,s=y
    return (mmul(M,N),(M[0]*s[0]+M[1]*s[1]+t[0], M[2]*s[0]+M[3]*s[1]+t[1]))
def minv(M):
    a,b,c,d=M; det=a*d-b*c
    return (d*det,-b*det,-c*det,a*det)
def ainv(x):
    M,t=x; N=minv(M)
    return (N,(-(N[0]*t[0]+N[1]*t[1]), -(N[2]*t[0]+N[3]*t[1])))
def apow(x,k):
    r=(ONE,(0,0))
    for _ in range(k): r=amul(x,r)
    return r
# name: (n, R, S0 or None, catalog gens)
G={
 'p1':(1,ONE,None,[]),
 'p2':(2,(-1,0,0,-1),None,[((-1,0,0,-1),(0,0))]),
 'pm':(1,ONE,((1,0,0,-1),(0,0)),[((1,0,0,-1),(0,0))]),
 'pg':(1,ONE,((1,0,0,-1),(1,0)),[((1,0,0,-1),(1,0))]),
 'cm':(1,ONE,((0,1,1,0),(0,0)),[((0,1,1,0),(0,0))]),
 'pmm':(2,(-1,0,0,-1),((1,0,0,-1),(0,0)),[((-1,0,0,-1),(0,0)),((1,0,0,-1),(0,0))]),
 'pmg':(2,(-1,0,0,-1),((1,0,0,-1),(1,0)),[((-1,0,0,-1),(0,0)),((1,0,0,-1),(1,0))]),
 'pgg':(2,(-1,0,0,-1),((1,0,0,-1),(1,1)),[((-1,0,0,-1),(0,0)),((1,0,0,-1),(1,1))]),
 'cmm':(2,(-1,0,0,-1),((0,1,1,0),(0,0)),[((-1,0,0,-1),(0,0)),((0,1,1,0),(0,0))]),
 'p4':(4,(0,-1,1,0),None,[((0,-1,1,0),(0,0))]),
 'p4m':(4,(0,-1,1,0),((1,0,0,-1),(0,0)),[((0,-1,1,0),(0,0)),((1,0,0,-1),(0,0))]),
 'p4g':(4,(0,-1,1,0),((1,0,0,-1),(1,1)),[((0,-1,1,0),(0,0)),((1,0,0,-1),(1,1))]),
 'p3':(3,(0,-1,1,-1),None,[((0,-1,1,-1),(0,0))]),
 'p3m1':(3,(0,-1,1,-1),((-1,1,0,1),(0,0)),[((0,-1,1,-1),(0,0)),((0,-1,-1,0),(0,0))]),
 'p31m':(3,(0,-1,1,-1),((1,-1,0,-1),(0,0)),[((0,-1,1,-1),(0,0)),((0,1,1,0),(0,0))]),
 'p6':(6,(1,-1,1,0),None,[((1,-1,1,0),(0,0))]),
 'p6m':(6,(1,-1,1,0),((1,-1,0,-1),(0,0)),[((1,-1,1,0),(0,0)),((0,1,1,0),(0,0))]),
}
SIG={'p1':(1,False,2,[],0),'p2':(2,False,0,[2,2,2],1),'pm':(2,False,1,[2,2],1),'pg':(2,False,1,[2],0),'cm':(2,False,1,[2],1),
'pmm':(4,False,0,[2,2,2,2],3),'pmg':(4,False,0,[2,2,2],2),'pgg':(4,False,0,[2,4],1),'cmm':(4,False,0,[2,2,2],3),'p4':(4,True,0,[2,4],1),
'p4m':(8,True,0,[2,2,2],5),'p4g':(8,True,0,[2,4],3),'p3':(3,False,0,[3,3],0),'p3m1':(6,False,0,[2],3),'p31m':(6,False,0,[6],3),'p6':(6,False,0,[6],1),'p6m':(12,False,0,[2,2],7)}
def pts(name):
    n,R,S,_=G[name]
    out=[]
    for eps in ([0,1] if S else [0]):
        for j in range(n):
            x=apow((R,(0,0)),j)
            if eps: x=amul(x,S)
            out.append((x,j,eps))
    return out
def shft(e,m,k): return (e[0],(e[1][0]+2*m,e[1][1]+2*k))
if __name__=="__main__":
    for name in G:
        P=pts(name)
        mats=[e[0][0] for e in P]
        assert len(set(mats))==len(mats)
        sig=SIG[name]
        assert len(P)==sig[0],name
        has4=any(apow((M,(0,0)),4)[0]==ONE and apow((M,(0,0)),2)[0]!=ONE for M in mats)
        assert has4==sig[1],name
        # order 2 cosets
        cnt=0
        for (e,j,eps) in P:
            if e[0]==ONE: continue
            ok=any(amul(shft(e,m,k),shft(e,m,k))==(ONE,(0,0)) for m in range(-3,4) for k in range(-3,4))
            cnt+=ok
        assert cnt==sig[4],(name,cnt)
        # catalog generators belong and generate: check each gen equals shft of some pt
        n,R,S,gens=G[name]
        for g in gens:
            assert any(g[0]==e[0] and (g[1][0]-e[1][0])%2==0 and (g[1][1]-e[1][1])%2==0 for (e,_,_) in P),(name,g)
    print("basic invariants OK")
