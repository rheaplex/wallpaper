import itertools, sys
from math import gcd
from model import G, SIG, mmul, amul, ainv, ONE
NAMES=list(G.keys())
T=[(ONE,(2,0)),(ONE,(-2,0)),(ONE,(0,2)),(ONE,(0,-2))]
def prod(w):
    r=(ONE,(0,0))
    for x in w: r=amul(r,x)
    return r
def build(name):
    cat=G[name][3]
    # reps by BFS over catalog generators
    reps={ONE:[T[0],T[1]]}
    frontier=[ONE]
    while frontier:
        nf=[]
        for M in frontier:
            for g in cat:
                w = ([] if M==ONE else reps[M])+[g]
                e=prod(w)
                if e[0] not in reps:
                    reps[e[0]]=w; nf.append(e[0])
        frontier=nf
    words=list(reps.values()); tab=[prod(w) for w in words]
    return cat,words,tab
def inG(tab,g):
    return any(e[0]==g[0] and (g[1][0]-e[1][0])%2==0 and (g[1][1]-e[1][1])%2==0 for e in tab)
def lookup(beta,M):
    for (m,v) in beta:
        if m==M: return v
    return 0
def N(sp,g):
    a1,a2,beta,d=sp
    return a1*g[1][0]+a2*g[1][1]+lookup(beta,g[0])
def emod(x,m): return x if m==0 else x%m
def spec_ok(tab,sp):
    a1,a2,beta,d=sp
    for e in tab:
        if N(sp,e)%2: return False
        M=e[0]
        if emod(2*(a1*(M[0]-1)+a2*M[2]),2*d) or emod(2*(a1*M[1]+a2*(M[3]-1)),2*d): return False
    for e in tab:
        for f in tab:
            if emod(N(sp,amul(e,f))-N(sp,e)-N(sp,f),2*d): return False
    return True
def homs(name,d,cat,words,tab):
    out=[]
    rng = range(d) if d else range(-2,3)
    for vals in itertools.product(rng,repeat=2+len(cat)):
        if d==0 and all(v==0 for v in vals): continue
        a1,a2=vals[0],vals[1]
        gv={g:v for g,v in zip(cat,vals[2:])}
        beta=[]
        for w,e in zip(words,tab):
            chi = 0 if e[0]==ONE else sum(gv[x] for x in w)
            b = 2*chi - (a1*e[1][0]+a2*e[1][1])
            if d: b%= (2*d)
            beta.append((e[0],b))
        sp=(a1,a2,beta,d)
        if spec_ok(tab,sp): out.append(sp)
    return out
def val(sp,g):
    return N(sp,g)//2
def psi_matches(specs,target,g):
    return all(emod(val(sp,g)-t,sp[3])==0 for sp,t in zip(specs,target))
def pool(tab,B):
    return [(e[0],(e[1][0]+2*a,e[1][1]+2*b)) for e in tab for a in range(-B,B+1) for b in range(-B,B+1)]
def lattice(vecs):
    # returns HNF basis rows [(a,b),(0,c)] of Z-span
    a=b=c=0
    basis=[]
    vs=[v for v in vecs if v!=(0,0)]
    # gcd-based
    g1=0
    for v in vs: g1=gcd(g1,v[0])
    if g1==0:
        g2=0
        for v in vs: g2=gcd(g2,v[1])
        return [] if g2==0 else [(0,g2)]
    # find combination giving first coord g1: use extended euclid over list
    cur=None
    for v in vs:
        if cur is None: cur=v; continue
        if v[0]==0: continue
        # ext gcd
        def eg(a,b):
            if b==0: return (a,1,0)
            g,x,y=eg(b,a%b); return (g,y,x-(a//b)*y)
        g,x,y=eg(cur[0],v[0])
        cur=(g,x*cur[1]+y*v[1])
    if cur[0]<0: cur=(-cur[0],-cur[1])
    # reduce others
    g2=0
    for v in vs:
        k=v[0]//cur[0]
        g2=gcd(g2,v[1]-k*cur[1])
    if g2==0: return [cur]
    return [(cur[0],cur[1]%g2),(0,g2)]
def inlat(B,w):
    if not B: return w==(0,0)
    if len(B)==1:
        v=B[0]
        if v[0]!=0:
            if w[0]%v[0]: return False
            k=w[0]//v[0]; return w[1]==k*v[1]
        return w[0]==0 and w[1]%v[1]==0
    (a,b),(_,c)=B
    if w[0]%a: return False
    k=w[0]//a
    return (w[1]-k*b)%c==0
def solve(name):
    cat,words,tab=build(name)
    r,tors=SIG[name][2],SIG[name][3]
    ds=[0]*r+list(tors)
    cands=[homs(name,d,cat,words,tab) for d in ds]
    P=pool(tab,2)
    # commutators
    Pc=pool(tab,1)
    comm={}
    for x in Pc:
        for y in Pc:
            k=amul(amul(x,y),amul(ainv(x),ainv(y)))
            assert amul(k,amul(y,x))==amul(x,y)
            if k not in comm: comm[k]=(x,y)
    tv=[k[1] for k in comm if k[0]==ONE]
    Lam=lattice(tv)
    # choose v1,v2
    def span_eq(vs): return lattice(vs)==Lam
    if len(Lam)==0: v1=v2=(0,0)
    elif len(Lam)==1:
        v1=next(v for v in tv if span_eq([v])); v2=(0,0)
        div = v1[0] if v1[0]!=0 else v1[1]
        if div<0: v1=(-v1[0],-v1[1])
    else:
        best=None
        for a in tv:
            for b in tv:
                if a[0]*b[1]-a[1]*b[0]>0 and span_eq([a,b]):
                    sc=abs(a[0])+abs(a[1])+abs(b[0])+abs(b[1])
                    if best is None or sc<best[0]: best=(sc,a,b)
        _,v1,v2=best
    for specs in itertools.product(*cands):
        specs=list(specs)
        duals=[]; ok=True
        for j in range(len(ds)):
            tp=[1 if k==j else 0 for k in range(len(ds))]; tn=[-x for x in tp]
            p=next((g for g in P if psi_matches(specs,tp,g)),None)
            n=next((g for g in P if psi_matches(specs,tn,g)),None)
            if p is None or n is None: ok=False;break
            duals.append((p,n))
        if not ok: continue
        # kernel cases
        cases=[]; good=True
        B=8
        for e in tab:
            K=[(a,b) for a in range(-B,B+1) for b in range(-B,B+1)
               if all(emod((N(sp,e)+2*(sp[0]*a+sp[1]*b))//2,sp[3])==0 for sp in specs)]
            if not K: cases.append((e,None)); continue
            rr=None
            for k in comm:
                if k[0]!=e[0]: continue
                if all(inlat(Lam,(e[1][0]+2*a-k[1][0],e[1][1]+2*b-k[1][1])) for (a,b) in K):
                    rr=k;break
            if rr is None: good=False;break
            cases.append((e,rr))
        if not good: continue
        return dict(name=name,cat=cat,words=words,tab=tab,specs=specs,duals=duals,comm=comm,v1=v1,v2=v2,cases=cases,ds=ds,Lam=Lam)
    raise Exception("no certificate for "+name)
if __name__=="__main__":
    for n in NAMES:
        c=solve(n)
        print(n,'ds',c['ds'],'Lam',c['Lam'],'v',c['v1'],c['v2'],'specs',[(s[0],s[1],s[3]) for s in c['specs']],'kernel lins',sum(1 for e,r in c['cases'] if r))
