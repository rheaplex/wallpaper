import sys
from gen import *
def I(x): return str(x) if x>=0 else f"({x})"
def J(x): return str(x)
def lg(g):
    (a,b,c,d),(s,t)=g
    return f"⟨⟨{J(a)}, {J(b)}, {J(c)}, {J(d)}⟩, ({J(s)}, {J(t)})⟩"
def mat(M): return "⟨%s, %s, %s, %s⟩"%tuple(J(x) for x in M)
def spec(sp):
    a1,a2,beta,d=sp
    return f"⟨{J(a1)}, {J(a2)}, [{', '.join(f'({mat(m)}, {J(v)})' for m,v in beta)}], {d}⟩"
def wrap(items,ind="    ",per=1):
    return "[\n"+",\n".join(ind+x for x in items)+"]"
def emit(c):
    n=c['name']; comm=c['comm']; v1,v2=c['v1'],c['v2']
    need=[(ONE,(0,0)),(ONE,v1),(ONE,(-v1[0],-v1[1])),(ONE,v2),(ONE,(-v2[0],-v2[1]))]+[r for e,r in c['cases'] if r]
    ks=[]
    for k in need:
        if k not in ks: ks.append(k)
    out=[]
    out.append(f"/-- Certificate for `{n}`. -/\ndef cert_{n} : Cert where")
    out.append("  words := "+wrap(["["+", ".join(lg(x) for x in w)+"]" for w in c['words']]))
    out.append("  tab := "+wrap([lg(e) for e in c['tab']]))
    out.append("  specs := "+wrap([spec(s) for s in c['specs']]))
    out.append("  duals := "+wrap([f"({lg(p)}, {lg(q)})" for p,q in c['duals']]))
    out.append("  comms := "+wrap([f"({lg(comm[k][0])}, {lg(comm[k][1])}, {lg(k)})" for k in ks]))
    out.append(f"  v1 := ({J(v1[0])}, {J(v1[1])})\n  v2 := ({J(v2[0])}, {J(v2[1])})\n")
    out.append(f"theorem cert_{n}_valid : cert_{n}.Valid (igensL .{n}) where")
    for f in ['htr','hw','htab','hgens','hcl','hspec','hdual','hcomm','hv']:
        out.append(f"  {f} := by decide")
    out.append("  hcase := by\n    intro e he a1 a2 h")
    out.append(f"    have he' : e ∈ ({wrap([lg(e) for e in c['tab']],'      ')} : List LatticeGen) := he")
    out.append("    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'")
    if len(c['tab'])>1:
        out.append("    rcases he' with "+" | ".join(["rfl"]*len(c['tab'])))
    else:
        out.append("    subst he'")
    rank=len(c['Lam'])
    for e,r in c['cases']:
        L=[]
        for j,sp in enumerate(c['specs']):
            mem="List.Mem.head _"
            for _ in range(j): mem=f"List.Mem.tail _ ({mem})"
            nn=N(sp,e)
            L.append(f"have h{j} : (({sp[3]} : ℕ) : ℤ) ∣ ({I(nn)} + ({I(sp[0])} * (2 * a1) + {I(sp[1])} * (2 * a2))) / 2 :=\n        h _ ({mem})")
            if sp[3]==0: L.append(f"rw [Nat.cast_zero, zero_dvd_iff] at h{j}")
        if r is None:
            L.append("exfalso; omega")
        else:
            k1=e[1][0]-r[1][0]; k2=e[1][1]-r[1][1]
            W1=f"({I(k1)} + 2 * a1)"; W2=f"({I(k2)} + 2 * a2)"
            if rank==2:
                D=v1[0]*v2[1]-v1[1]*v2[0]
                C1=f"(({I(v2[1])} * {W1} - {I(v2[0])} * {W2}) / {D})"
                C2=f"(({I(v1[0])} * {W2} - {I(v1[1])} * {W1}) / {D})"
            elif rank==1:
                C1 = f"({W1} / {v1[0]})" if v1[0]!=0 else f"({W2} / {v1[1]})"
                C2="0"
            else: C1=C2="0"
            L.append(f"refine ⟨({lg(r)} : LatticeGen), by decide, rfl, {C1}, {C2}, ?_, ?_⟩")
            L.append(f"· show ({I(e[1][0])} : ℤ) + 2 * a1 - {I(r[1][0])} = {C1} * {I(v1[0])} + {C2} * {I(v2[0])}\n        omega")
            L.append(f"· show ({I(e[1][1])} : ℤ) + 2 * a2 - {I(r[1][1])} = {C1} * {I(v1[1])} + {C2} * {I(v2[1])}\n        omega")
        out.append("    · "+"\n      ".join(L))
    return "\n".join(out)+"\n"
HEAD='''import Submission.RouteA.AbelCert

/-!
# Abelianization certificates for the seventeen groups

Generated data (characters, dual elements, commutators) for each catalog entry, checked by
`decide` and `omega`.  `abelianization` states the result for the standard models.
-/

namespace Submission.WallpaperCatalog

open CrystallographicRestriction Submission.Plane

set_option maxRecDepth 100000

'''
TAIL='''
/-! ### The abelianization columns of the signature table -/

/-- The abelian group recorded by the two abelianization fields of a signature:
`ℤ ^ abelFreeRank × ∏ ZMod dᵢ` over the entries `dᵢ` of `abelTorsion`
(`ZMod 0` is `ℤ`; the product ends in a trivial factor `Unit`). -/
def SigGroup (σ : InvariantSignature) : Type :=
  CompType (List.replicate σ.abelFreeRank 0 ++ σ.abelTorsion)

instance (σ : InvariantSignature) : AddCommGroup (SigGroup σ) :=
  inferInstanceAs (AddCommGroup (CompType _))

/-- **The abelianization columns are real**: for every catalog entry, the standard model
admits a homomorphism onto `ℤ ^ abelFreeRank × ∏ ZMod (abelTorsion)ᵢ` whose kernel lies in
the commutator subgroup, i.e. its abelianization is that group. -/
theorem abelianization (i : WallpaperId) : AbelIs (std (toWG i)) (SigGroup (signature i)) := by
  cases i
'''
if __name__=="__main__":
    # usage: python3 emit.py <output path of Submission/RouteA/AbelData.lean>
    body=HEAD+"\n".join(emit(solve(n)) for n in NAMES)+TAIL
    for n in NAMES:
        body+=f"  · exact cert_{n}.abel cert_{n}_valid (tau_im _) (std_eq_act _)\n"
    body+="\nend Submission.WallpaperCatalog\n"
    open(sys.argv[1],'w').write(body)
