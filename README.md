# **Formalizing the 17 Wallpaper Groups in Lean 4 Under Buzzard's Verification Protocol**

Formalizing the classification of the 17 planar crystallographic (wallpaper) groups in Lean 4—proving crystallographicCount 2 \= 17 over the Euclidean plane—bridges the formal-aesthetics programme in your *Artist's Models* notebook (alongside lean4\_formal\_aesthetics\_suite.zip, ArtStudio.lean, and ColorVerified/) with modern proof-verification engineering. To follow best practice as articulated in Kevin Buzzard's November 12, 2026 Xena Project guide (*"…and the proof is checked in Lean"*), the workspace is structured around a hard, file-level trust boundary:

> * **Trusted Specification & Build Configuration:** lakefile.toml, lean-toolchain, config.json, ChallengeDeps.lean, Challenge.lean, and the root-namespace bridge Solution.lean.  
> * **Untrusted Proof Implementation:** Submission.lean (housing Submission.Bridge and the final theorem) together with the submodules under Submission/ that it imports, which carry the classification itself (Section 4). The Route A material (Section 2) is a **separate build path**: it lives under Submission/RouteA/, is aggregated by Submission/RouteA.lean, is not imported by Submission.lean or Solution.lean, and is built with `just routea` (`lake build Submission.RouteA`).

As of late 2026, the full planar classification theorem over ${R}^{2}$ remains an open benchmark challenge in lean-eval (wallpaper\_groups\_17, authored by Kim Morrison, with no accepted solver yet). Mathlib4 supplies core building blocks—EuclideanSpace, AffineIsometryEquiv, AffineEquiv, IsZLattice, Matrix.orthogonalGroup, and GroupCohomology.LowDegree—but lacks a crystallographic-group framework, Bieberbach's theorems, 2D point-group classification, and 2D extension-cohomology classification. While public Lean proofs of the 2D crystallographic restriction exist and a general-dimension crystallographic restriction development was registered in Palomar on October 15, 2026 (PALOMAR-2026-10-15-000017), its registry entry explicitly excludes the wallpaper and space groups as well as integral conjugacy.  
**Verification Status:** The workspace compiles under `leanprover/lean4:v4.36.0` with Mathlib `v4.36.0`: `lake build` completes with no errors and no linter warnings other than the intentional `sorry` in the read-only target `Challenge.lean`. Both bridge obligations (Bridge.finite\_and\_upper\_bound\_17 and Bridge.lower\_bound\_17) are discharged, and `#print axioms there_are_17_wallpaper_groups` reports only propext, Classical.choice, and Quot.sound (no sorryAx, no native\_decide). `lake comparator --config config.json` and `lake comparator --paranoid --config config.json` both accept the solution (Lean's kernel in default and paranoid mode, lean4lean, nanoda, con-leche and con-ron), and `lake env leanchecker --fresh Solution` replays `Solution` and all its imports with exit code 0; see Section 5 for the exact commands. Three things should be audited by a human: (a) the proof body of `affinelyEquivalent_equivalence` in ChallengeDeps.lean did not compile and was rewritten (no definition or statement changed); (b) the bridge lemmas are proved by a direct classification over ℂ (Section 4), not by the Route A pipeline of Section 2; (c) the Route A material is a separate build path that the final theorem does not depend on; its catalog and its whole signature table are now proved about the same seventeen models, while its cohomological reading is not formalized — the "Status of Route A" list in Section 2 gives the details.

## **1\. The Workspace & Trust Architecture: Applying Buzzard's Four Questions**

Buzzard's November 2026 checklist responds directly to large-scale AI theorem dumps—notably OpenAI's 722-paper release, where formal code occasionally misstated the headline claim or diverged from companion PDFs. Because Lean separates a theorem's *statement* from its *proof*, compilation alone shows only that *some* formal proposition holds—not that it matches the intended mathematics or avoided kernel/metaprogramming exploits. Buzzard's four sequential verification gates map directly onto the files in our wallpaper\_groups\_17 workspace:

> 1. **Statement Matching (ChallengeDeps.lean, Challenge.lean, Solution.lean):** Confirm that the standalone, read-only ChallengeDeps.lean and Challenge.lean faithfully encode the headline theorem there\_are\_17\_wallpaper\_groups : crystallographicCount 2 \= 17, while Solution.lean re-exports Submission.there\_are\_17\_wallpaper\_groups into the root namespace without permitting Submission.lean to shadow root identifiers.  
> 2. **Sandboxed Compilation (lakefile.toml, lean-toolchain):** Build the four library targets (ChallengeDeps, Challenge, Solution, Submission) defined in lakefile.toml with autoImplicit \= false inside an isolated Linux bubblewrap sandbox (--unshare-net) or disposable VM so untrusted tactics or build scripts cannot touch the host.  
> 3. **Proof and Axiom Integrity (config.json \+ lake comparator):** Run lake comparator (built into core Lake since Lean v4.35.0+, pinned here via lean-toolchain at leanprover/lean4:v4.36.0) against config.json to confirm that Solution proves the exact statement in Challenge using only propext, Classical.choice, and Quot.sound—rejecting sorryAx, custom axioms, and \_native evaluation axioms.  
> 4. **Multi-Kernel Paranoid Replay (leanchecker \+ lake comparator \--paranoid):** Replay .olean outputs with lake env leanchecker \--fresh Solution (the checker formerly distributed as lean4checker now ships inside the toolchain) and lake comparator \--paranoid \--config config.json across Lean's official kernel, con-leche, con-ron, lean4lean, and nanoda.

### **Workspace File Manifest**

| File Name | Trust Role | Key Contents & Verification Responsibility |
| :---- | :---- | :---- |
| lean-toolchain | Trusted Config | Pins leanprover/lean4:v4.36.0 (ensuring native lake comparator support). |
| lakefile.toml | Trusted Config | Defines package wallpaper\_groups\_17, sets autoImplicit \= false and pp.unicode.fun \= true, requires mathlib, and declares four \[\[lean\_lib\]\] targets: ChallengeDeps, Challenge, Solution, Submission. |
| config.json | Trusted Config | Declares "challenge\_module": "Challenge", "solution\_module": "Solution", "theorem\_names": \["there\_are\_17\_wallpaper\_groups"\] (the key this Lake's comparator expects), and "permitted\_axioms": \["propext", "Classical.choice", "Quot.sound"\]. |
| ChallengeDeps.lean | Trusted Spec (Read-Only) | Defines Euc, EucMotion, translation, IsProperlyDiscontinuous, HasFullRankTranslations, CrystallographicGroup, AffinelyEquivalent, crystallographicSetoid, and crystallographicCount inside namespace WallpaperSpec. |
| Challenge.lean | Trusted Spec (Read-Only) | Declares the single unmodifiable benchmark target theorem there\_are\_17\_wallpaper\_groups : crystallographicCount 2 \= 17 := by sorry. |
| Solution.lean | Trusted Bridge (Read-Only) | Imports ChallengeDeps and Submission, re-exporting Submission.there\_are\_17\_wallpaper\_groups at root scope so untrusted code stays boxed inside namespace Submission. |
| Submission.lean | Untrusted Proof | Imports Submission/Transfer.lean; implements Bridge (finite\_and\_upper\_bound\_17, lower\_bound\_17) and states the final theorem. Does not import Route A. |
| Submission/RouteA.lean and Submission/RouteA/\*.lean | Route A (separate build path) | Restriction.lean (Mat2Z), SNF.lean (UnimodularSNFCert), CharLattice.lean (translationSubgroup and its uniqueness), Catalog.lean (WallpaperId, LatticeGen, generators, signature, `generated`), Signature.lean (`signature_values`), IntModel.lean (`std_eq_act`), AbelCert.lean and AbelData.lean (`abelianization`), Table.lean (`signature_table`). Not used by the final theorem; see Section 2. |
| scripts/comparator-bwrap, scripts/abel\_cert/, justfile | Tooling | `just prove`, `just axioms`, `just audit`, `just routea`, `just routea-data`. comparator-bwrap is a `bwrap` launcher that keeps the comparator's sandbox working on NixOS and passes straight through elsewhere. scripts/abel\_cert/ holds the Python search that generates Submission/RouteA/AbelData.lean; its output is untrusted data that Lean checks. |
| Submission/Plane.lean, Lattice.lean, Models.lean, Structure.lean, Rotations.lean, Normalize.lean, Classify.lean, Invariants.lean, Distinct.lean, Transfer.lean | Untrusted Proof (Submodules) | The classification actually used to discharge Submission.Bridge; see Section 4. |
| Submission/Internal/\*.lean | Unused leftovers | Older duplicates of Parts 1 and 3, superseded by Submission/RouteA/Restriction.lean and Submission/RouteA/CharLattice.lean; not imported by the build and safe to delete. |

### **Blocking Autoformalization Failure Modes Across ChallengeDeps.lean, lakefile.toml, and Solution.lean**

Each structural safeguard in the trusted files blocks a specific autoformalization failure mode:

| Failure Mode | How It Would Corrupt a Wallpaper-Group Proof | Safeguard Enforced in Workspace Files |
| :---- | :---- | :---- |
| **Definitional Stubbing** | Defining crystallographicCount 2 := 17 directly or defining WallpaperGroup as Fin 17, reducing the theorem to rfl. | ChallengeDeps.lean defines CrystallographicGroup from first principles over EuclideanSpace ℝ (Fin d) and AffineIsometryEquiv (≃ᵃⁱ\[ℝ\]). |
| **Root-Identifier Shadowing / Implicit Binder Injection** | Redefining crystallographicCount in the solution file or exploiting autoImplicit typos in theorem signatures to prove a quantified dummy variable. | lakefile.toml enforces autoImplicit \= false, and Solution.lean keeps all proof code strictly boxed inside namespace Submission while importing ChallengeDeps directly. |
| **Degenerate Carrier / Missing Discreteness** | Omitting proper discontinuity admits dense translation groups (${Q}^{2}$) or continuous rotations $SO(2)$, making the count infinite or Nat.card \= 0\. | ChallengeDeps.lean encodes IsProperlyDiscontinuous via local finiteness of return sets { g : G \| dist (g.1 x) x ≤ r }.Finite on Euc d. |
| **Conclusion Weakening / Missing Cocompactness** | Omitting full-rank translations admits the 7 frieze groups and infinitely many rosette groups ${C}_{n},{D}_{n}$. | ChallengeDeps.lean requires HasFullRankTranslations: d LinearIndependent ℝ translation vectors inside G. |
| **Wrong Equivalence Relation** | Counting up to *isometric* conjugacy yields uncountably many classes, whereas pure abstract isomorphism hides geometric conjugacy. | ChallengeDeps.lean counts quotient classes of crystallographicSetoid d under AffinelyEquivalent (Euc d ≃ᵃ\[ℝ\] Euc d). |
| **Native Evaluation / Axiom Leakage** | Using native\_decide or bv\_decide (appropriate for hardware bit-blasting as in ColorVerified/SWAR8.lean, but trusted to the C compiler) emits \_native axioms that external kernels (con-leche, con-ron, nanoda) reject. | config.json restricts permitted\_axioms to \["propext", "Classical.choice", "Quot.sound"\], and Submission.lean uses only pure kernel decide. |

### 

### **Subtleties**

Two subtleties in ChallengeDeps.lean are crucial during human statement auditing:

> 1. **Nat.card forces an explicit finiteness proof:** Because Nat.card in Mathlib returns 0 on infinite types, proving crystallographicCount 2 \= 17 requires proving Finite (Quotient (crystallographicSetoid 2)) explicitly—which is why Submission.Bridge.finite\_and\_upper\_bound\_17 bundles Finite (Quotient (crystallographicSetoid 2)) ∧ crystallographicCount 2 ≤ 17\.  
> 2. **Chiral vs. General Affine Equivalence in 2D:** Unlike dimension 3—where orientation-preserving affine conjugacy (230) differs from general affine conjugacy (219) by 11 chiral pairs—both counts equal 17 in ${R}^{2}$. Every orientation-preserving wallpaper group (p1, p2, p3, p4, p6) is symmorphic and normalized by an explicit $\det =-1$ matrix in $GL(2,Z)$ ($diag(1,-1)$ for p1, p2, p4; \$\\begin{psmallmatrix}0 & 1\\\\ 1 & 0\\end{psmallmatrix}\$ for p3, p6), while the other 12 groups already contain orientation-reversing elements.

## **2\. Proof Architecture: Mapping Bieberbach–Cohomology Directly onto Submission.lean**

Two canonical textbook proofs establish that 17 wallpaper groups exist: **Route A (Algebraic Bieberbach–Cohomology Classification)** and **Route B (Conway's Magic Theorem via 2D Orbifold Euler Characteristics)**. Comparing them against Mathlib4 shows why Submission.lean is built around Route A:

| Architectural Criterion | Route A: Bieberbach \+ Arithmetic Classes \+ H1(P,R2/Z2)H^1(P, \\mathbb{R}^2/\\mathbb{Z}^2)H1(P,R2/Z2) (Submission.lean) | Route B: Conway's Magic Theorem (Orbifold Euler Characteristic) |
| :---- | :---- | :---- |
| **Alignment with ChallengeDeps.lean** | Direct: translates AffineIsometryEquiv directly into \$O(2) \\ltimes \\mathbb{R}^2\$ and integer matrices in Submission.CrystallographicRestriction.Mat2Z. | Indirect: requires constructing quotient 2-orbifolds ${R}^{2}/G$ and proving a flat-metric uniformization theorem. |
| **Mathlib4 Infrastructure Readiness** | High: IsZLattice, Matrix.orthogonalGroup, LinearIsometryEquiv, and integer linear algebra exist. | Low: Mathlib4 lacks surface triangulation, compact surface classification (topological\_classification\_of\_surfaces is itself an open lean-eval challenge), and orbifold covers. |
| **Numerical & Kernel Hygiene** | Pure integer algebra (Mat2Z, UnimodularSNFCert, doubled-shift LatticeGen) avoiding floating-point drift—echoing exact algebraic geometry practices in Artist's Models. | Compact enumeration of 17 cost-2 strings, but heavy continuous topology to prove bijection with subgroups of EucMotion 2\. |
| **Extensibility to 3D (space\_groups\_230)** | Scales directly to 14 Bravais lattices, 32 point groups, and 230/219 space groups. | Breaks down: 3-orbifold symbols do not provide a cost-2 bijection for the 230 space groups. |

### **Status of Route A**

The theorem is **not** proved along Route A; Section 4 describes the proof that is. Route A is a separate build path (`just routea`), and the following is its exact status. Every theorem named here depends only on propext, Classical.choice and Quot.sound.

> * **Proved, about the same seventeen models the classification uses:**  
>   – the catalog generators generate the models (`WallpaperCatalog.generated`), and each model is the faithful image of the integer monoid they generate (`std_eq_act`);  
>   – **all five columns of the signature table** are the values of explicitly defined invariants of those models (`WallpaperCatalog.signature_table`): point-group order, order-four flag and involution cosets (`signature_values`), and the abelianization (`abelianization`);  
>   – the translation subgroup of any crystallographic group in any dimension is its unique maximal normal abelian subgroup and is carried to the translation subgroup by every abstract group isomorphism (`CharacteristicLattice.translationSubgroup_unique`, `map_translationSubgroup`);  
>   – the integer crystallographic restriction (Part 1).  
> * **What `abelianization` says precisely:** for each entry there is a map from the model onto ${Z}^{r}\times \prod Z/{d}_{i}$ (with $r$ = abelFreeRank and ${d}_{i}$ the entries of abelTorsion) that is multiplicative on the model and whose kernel lies in the commutator subgroup. It is proved from a per-group certificate — coset table, integer-linear characters, dual elements, explicit commutators — found by the Python search in scripts/abel\_cert/ and checked in Lean by `decide` and `omega`. It is not stated through Mathlib's `Abelianization`, and no theorem yet says that the signature invariants are preserved by affine equivalence, so the table is not an alternative proof of the lower bound.  
> * **Not connected:** the Smith-normal-form certificates of Part 2 are verified matrix identities; nothing in Lean relates them to ${H}^{1}(P,{R}^{2}/{Z}^{2})$ or to extensions. The 13 arithmetic classes and the count $5+5+2+3+2=17$ are prose.  
> * **Cohomology path: evaluated and not pursued.** Mathlib v4.36.0 has group cohomology with its low-degree API and long exact sequence, but lacks the link between ${H}^{2}$ and extensions, vanishing for finite groups with invertible order, the classification of finite subgroups of $GL(2,Z)$, and the dictionary between plane groups and cocycle classes; a complete proof of the count along this route was estimated at 4–8 thousand lines.

Route A organizes the material into a five-part pipeline tracing **5 crystallographic rotation orders $\rightarrow$ 10 geometric point groups $\rightarrow$ 13 arithmetic crystal classes ($Z$\-classes in $GL(2,Z)$) $\rightarrow$ 17 wallpaper groups**:

### **Part 1 (Submission.CrystallographicRestriction, in Submission/RouteA/Restriction.lean): Pure-Integer $SL(2,Z)$ Cayley–Hamilton**

Choosing a $Z$\-basis of the translation lattice $\Lambda$ conjugates the rotational point group ${P}^{+}=P\cap SO(2)$ into $SL(2,Z)$ with trace $2\cos \theta \in [-2,2]\cap Z=\{-2,-1,0,1,2\}$. In Submission/RouteA/Restriction.lean, Mat2Z.crystallographic\_restriction\_2d avoids Real.cos and cyclotomic polynomials altogether, resolving all five integer traces purely via Mat2Z.cayley\_hamilton\_sl2 (${M}^{2}=(trM)M-I$):

> * tr \= 2: pow\_of\_tr\_two proves ${M}^{n}=I+n(M-I)$, and eq\_one\_of\_tr\_two deduces $M=I$ (order 1).  
> * tr \= \-2: eq\_negOne\_of\_tr\_neg\_two applies eq\_one\_of\_tr\_two to $N=-M$ at even exponent $2n$ to deduce $M=-I$ (order 2).  
> * tr \= \-1: \$M^2 \= \-M \- I \\implies M^3 \= I\$ (order 3).  
> * tr \= 0: \$M^2 \= \-I \\implies M^4 \= I\$ (order 4).  
> * tr \= 1: \$M^2 \= M \- I \\implies M^3 \= \-I \\implies M^6 \= I\$ (order 6).

This restricts planar point groups to 10 geometric classes (${C}_{1},{C}_{2},{C}_{3},{C}_{4},{C}_{6},{D}_{1},{D}_{2},{D}_{3},{D}_{4},{D}_{6}$), three of which (${D}_{1},{D}_{2},{D}_{3}$) split into two $GL(2,Z)$\-conjugacy classes each (${D}_{1,rect}$ vs. ${D}_{1,rhomb}$, ${D}_{2,rect}$ vs. ${D}_{2,rhomb}$, and ${D}_{3,m1}$ vs. ${D}_{3,1m}$), giving **13 arithmetic crystal classes**.

### **Part 2 (Submission.SNFCertificates, in Submission/RouteA/SNF.lean): Pure-Kernel Unimodular Smith Normal Form Certificates**

For each arithmetic class $P\leq GL(2,Z)$, extensions $0\rightarrow {Z}^{2}\rightarrow G\rightarrow P\rightarrow 1$ modulo origin shifts are classified by \$H^2(P, \\mathbb{Z}^2) \\cong H^1(P, \\mathbb{R}^2/\\mathbb{Z}^2)\$. Writing the 1-cocycle defining relations as an integer matrix $A\in {Z}^{2r\times 2m}$, vanishing real cohomology (${H}^{1}(P,{R}^{2})=0$) gives an exact isomorphism:

\$\$H^1(P, \\mathbb{R}^2/\\mathbb{Z}^2) \\;\\cong\\; \\mathrm{Tors}\\\!\\left(\\mathbb{Z}^{2r} / A(\\mathbb{Z}^{2m})\\right) \\;\\cong\\; \\prod\_{d\_i \> 1} \\mathbb{Z}/d\_i\\mathbb{Z}\$\$  
where ${d}_{i}$ are the Smith Normal Form diagonal entries of $A$.  
**Not formalized:** the isomorphism above and its use are prose; the Lean code in this part only checks the matrix identities described next.

Rather than formalizing a general PID Smith Normal Form algorithm in Lean, Submission.SNFCertificates defines UnimodularSNFCert storing explicit integer matrices (m, n, A, D, U, Uinv, V, Vinv) over RawMat := List (List Int). Its Boolean validator UnimodularSNFCert.valid checks five exact matrix equalities in Lean's pure kernel via by decide:

$$U{U}^{-1}={I}_{m},{U}^{-1}U={I}_{m},V{V}^{-1}={I}_{n},{V}^{-1}V={I}_{n},UAV=D.$$

In Submission/RouteA/SNF.lean, four explicit certificates cover the key dihedral splittings and non-symmorphic classes:

> * **cert\_D1\_rect (cert\_D1\_rect\_valid):** $2\times 2$ matrix $A=diag(2,0)=D$, certifying \$H^1 \\cong \\mathbb{Z}/2\\mathbb{Z}\$ (pm, pg).  
> * **cert\_D1\_rhomb (cert\_D1\_rhomb\_valid):** $2\times 2$ matrix \$A \= \\begin{psmallmatrix}1 & 1\\\\ 1 & 1\\end{psmallmatrix}\$ reduced via unimodular $U,V$ to $D=diag(1,0)$, certifying ${H}^{1}=0$ (cm).  
> * **cert\_D2\_rect (cert\_D2\_rect\_valid):** $6\times 4$ matrix $A$ reduced to $D$ with diagonal \[2, 2, 0, 0\], certifying \$H^1 \\cong (\\mathbb{Z}/2\\mathbb{Z})^2\$ (4 cocycles; the axis-swap normalizer \$\\begin{psmallmatrix}0 & 1\\\\ 1 & 0\\end{psmallmatrix} \\in N\_{GL(2,\\mathbb{Z})}(D\_{2,\\text{rect}})\$ merges $(1,0)$ and $(0,1)$ into pmg, yielding 3 groups: pmm, pmg, pgg).  
> * **cert\_D4 (cert\_D4\_valid):** $6\times 4$ matrix $A$ reduced to $D$ with diagonal \[1, 2, 0, 0\], certifying \$H^1 \\cong \\mathbb{Z}/2\\mathbb{Z}\$ (p4m, p4g).

(The remaining four dihedral classes—${D}_{2,rhomb},{D}_{3,m1},{D}_{3,1m},{D}_{6}$—all have SNF invariant factors equal to 1, and all five cyclic classes ${C}_{1},{C}_{2},{C}_{3},{C}_{4},{C}_{6}$ have invertible $R-I$ over $R$, giving ${H}^{1}=0$ across the other 9 classes and summing to $5+5+2+3+2=17$).

### **Part 3 (Submission.CharacteristicLattice, in Submission/RouteA/CharLattice.lean): Characteristic Translation Subgroup**

For a crystallographic group $G$ in any dimension $d$, `translationSubgroup G` is the subgroup of elements with identity linear part; `mem_translationSubgroup_iff` shows these are exactly the pure translations in $G$. The file proves:

> 1. **linearIsometry\_eq\_self\_of\_sq\_sub\_eq\_zero:** if $M\in O(d)$ satisfies $M(Mx-x)=Mx-x$ then $Mx=x$.  
> 2. **normal\_abelian\_le\_translationSubgroup:** every normal abelian subgroup $N$ of $G$ lies in the translation subgroup (commuting $g\in N$ with $[g,translation\,w]=translation(Mw-w)\in N$ forces $M(Mw-w)=Mw-w$, so $M=I$ on the full-rank span of the translations).  
> 3. **translationSubgroup\_normal, translationSubgroup\_comm, translationSubgroup\_unique:** the translation subgroup is itself normal and abelian, hence it is the unique maximal normal abelian subgroup.  
> 4. **map\_translationSubgroup:** every abstract group isomorphism between two crystallographic groups maps the translation subgroup of one onto that of the other.

### **Part 4 (Submission.WallpaperCatalog, in Submission/RouteA/Catalog.lean, Signature.lean, IntModel.lean, AbelCert.lean, AbelData.lean, Table.lean): Doubled-Shift Generators & 5-Field Separating Signatures**

To represent half-lattice glide shifts ($\frac{1}{2}$) without rationals or floats, Submission.WallpaperCatalog defines LatticeGen with lin : Mat2Z and twiceShift : Int × Int storing (2 \* tx, 2 \* ty) for every WallpaperId in allWallpapers (allWallpapers\_length : allWallpapers.length \= 17).  
Each WallpaperId is paired with a decidable 5-field InvariantSignature derived solely from characteristic \$\\Lambda \\trianglelefteq G\$:

> 1. pointGroupOrder : Nat ($|G/\Lambda |$)  
> 2. pointGroupHasOrder4 : Bool (distinguishes cyclic ${C}_{4}$ in p4 from Klein four-group ${D}_{2}$ in pgg, where both have $|P|=4$, \$G^{\\text{ab}} \\cong \\mathbb{Z}/2\\mathbb{Z} \\times \\mathbb{Z}/4\\mathbb{Z}\$, and ord2Cosets \= 1\)  
> 3. abelFreeRank : Nat (free $Z$\-rank of ${G}^{ab}$)  
> 4. abelTorsion : List Nat (invariant factors of $Tors({G}^{ab})$)  
> 5. ord2Cosets : Nat (number of non-identity cosets of $\Lambda$ in $G$ containing an element of order 2\)

WallpaperCatalog.signatures\_pairwise\_distinct proves (allWallpapers.map signature).Nodup via pure kernel decide, certifying all $17\times 16/2=136$ pairwise separations of the table entries.

The catalog is tied to the models of Section 4 as follows. `toWG` / `wgEquiv` identify each WallpaperId with the model of the same name. `LatticeGen.act τ g` is the real-affine map of ℂ whose matrix in the basis $(1,\tau)$ is g.lin and whose translation part is g.twiceShift / 2, with $\tau =i$ for the square-lattice entries and $\tau ={e}^{2\pi i/3}$ for the hexagonal ones. **`generated`** proves that the closure under composition of the translations by $\pm 1,\pm \tau$ and the catalog generators is exactly `Plane.std (toWG i)`. In Signature.lean, for any plane group $S$, `pointOrder S` counts linear parts (two elements have the same linear part iff they differ by a translation of $S$: `lin_eq_iff`), `HasOrder4 S` asks for a linear part of order four, and `ord2Cosets S` counts the non-identity linear parts whose coset contains an involution; **`signature_values`** proves that fields 1, 2 and 5 of `signature i` are these invariants of `Plane.std (toWG i)`. For fields 3 and 4, IntModel.lean makes LatticeGen a monoid and shows that `LatticeGen.act τ` is an injective homomorphism whose image on the monoid generated by the catalog generators is the model (`std_eq_act`); AbelCert.lean reduces "the abelianization is ${Z}^{r}\times \prod Z/{d}_{i}$" to a finite certificate (`Cert.abel`); AbelData.lean supplies and checks one certificate per group; and **`abelianization`** concludes. **`signature_table`** in Table.lean packages all five fields.

## **3\. Complete Catalog of the 17 Wallpaper Groups in Submission.WallpaperCatalog**

The table below cross-references the standard crystallographic data for all 17 wallpaper groups against the twiceShift generator encodings and 5-field InvariantSignature values in Submission/RouteA/Catalog.lean. Proved in Lean: the generators column (`generated`) and all five signature columns (`signature_table`). Not proved in Lean: the Conway, Arith. Class and H1 columns.

| \# | WallpaperId | Conway | Arith. Class | H1 Cert / Value | WallpaperCatalog.generators (lin, twiceShift \= (2tx, 2ty)) | pointGroupOrder | pointGroupHasOrder4 | abelFreeRank | abelTorsion | ord2Cosets |
| :---- | :---- | :---- | :---- | :---- | :---- | :---- | :---- | :---- | :---- | :---- |
| 1 | .p1 | o | ${C}_{1}$ | $0$ | \[\] (lattice ${Z}^{2}$ only) | 1 | false | 2 | \[\] | 0 |
| 2 | .p2 | 2222 | ${C}_{2}$ | $0$ | \[(-I, (0, 0))\] | 2 | false | 0 | \[2, 2, 2\] | 1 |
| 3 | .pm | \*\* | ${D}_{1,rect}$ | cert\_D1\_rect ($Z/2$) | \[(diag(1,-1), (0, 0))\] | 2 | false | 1 | \[2, 2\] | 1 |
| 4 | .pg | ×× | ${D}_{1,rect}$ | cert\_D1\_rect ($Z/2$) | \[(diag(1,-1), (1, 0))\] | 2 | false | 1 | \[2\] | 0 |
| 5 | .cm | \*× | ${D}_{1,rhomb}$ | cert\_D1\_rhomb ($0$) | \[(\[\[0,1\],\[1,0\]\], (0, 0))\] | 2 | false | 1 | \[2\] | 1 |
| 6 | .pmm | \*2222 | ${D}_{2,rect}$ | cert\_D2\_rect ($(Z/2{)}^{2}$) | \[(-I, (0, 0)), (diag(1,-1), (0, 0))\] | 4 | false | 0 | \[2, 2, 2, 2\] | 3 |
| 7 | .pmg | 22\* | ${D}_{2,rect}$ | cert\_D2\_rect ($(Z/2{)}^{2}$) | \[(-I, (0, 0)), (diag(1,-1), (1, 0))\] | 4 | false | 0 | \[2, 2, 2\] | 2 |
| 8 | .pgg | 22× | ${D}_{2,rect}$ | cert\_D2\_rect ($(Z/2{)}^{2}$) | \[(-I, (0, 0)), (diag(1,-1), (1, 1))\] | 4 | false | 0 | \[2, 4\] | 1 |
| 9 | .cmm | 2\*22 | ${D}_{2,rhomb}$ | $0$ | \[(-I, (0, 0)), (\[\[0,1\],\[1,0\]\], (0, 0))\] | 4 | false | 0 | \[2, 2, 2\] | 3 |
| 10 | .p4 | 442 | ${C}_{4}$ | $0$ | \[(\[\[0,-1\],\[1,0\]\], (0, 0))\] | 4 | true | 0 | \[2, 4\] | 1 |
| 11 | .p4m | \*442 | ${D}_{4}$ | cert\_D4 ($Z/2$) | \[(\[\[0,-1\],\[1,0\]\], (0, 0)), (diag(1,-1), (0, 0))\] | 8 | true | 0 | \[2, 2, 2\] | 5 |
| 12 | .p4g | 4\*2 | ${D}_{4}$ | cert\_D4 ($Z/2$) | \[(\[\[0,-1\],\[1,0\]\], (0, 0)), (diag(1,-1), (1, 1))\] | 8 | true | 0 | \[2, 4\] | 3 |
| 13 | .p3 | 333 | ${C}_{3}$ | $0$ | \[(\[\[0,-1\],\[1,-1\]\], (0, 0))\] | 3 | false | 0 | \[3, 3\] | 0 |
| 14 | .p3m1 | \*333 | ${D}_{3,m1}$ | $0$ | \[(\[\[0,-1\],\[1,-1\]\], (0, 0)), (\[\[0,-1\],\[-1,0\]\], (0, 0))\] | 6 | false | 0 | \[2\] | 3 |
| 15 | .p31m | 3\*3 | ${D}_{3,1m}$ | $0$ | \[(\[\[0,-1\],\[1,-1\]\], (0, 0)), (\[\[0,1\],\[1,0\]\], (0, 0))\] | 6 | false | 0 | \[6\] | 3 |
| 16 | .p6 | 632 | ${C}_{6}$ | $0$ | \[(\[\[1,-1\],\[1,0\]\], (0, 0))\] | 6 | false | 0 | \[6\] | 1 |
| 17 | .p6m | \*632 | ${D}_{6}$ | $0$ | \[(\[\[1,-1\],\[1,0\]\], (0, 0)), (\[\[0,1\],\[1,0\]\], (0, 0))\] | 12 | false | 0 | \[2, 2\] | 7 |

Every near-collision resolves transparently in WallpaperCatalog.signature:

> * **.pg vs. .cm:** Both have (2, false, 1, \[2\], \_), separated by ord2Cosets (0 for torsion-free .pg vs. 1 for symmorphic .cm).  
> * **.pmg vs. .cmm:** Both have (4, false, 0, \[2, 2, 2\], \_), separated by ord2Cosets (2 for .pmg vs. 3 for .cmm).  
> * **.pgg vs. .p4:** Both share pointGroupOrder \= 4, abelFreeRank \= 0, abelTorsion \= \[2, 4\], and ord2Cosets \= 1, separated by pointGroupHasOrder4 (false for ${D}_{2}$ in .pgg vs. true for ${C}_{4}$ in .p4).  
> * **.p3m1 vs. .p31m:** Both share (6, false, 0, \_, 3), separated by abelTorsion (\[2\] for .p3m1 vs. \[6\] for .p31m).

## **4\. How Submission.Bridge Is Discharged**

The roadmap originally planned here (Bieberbach2D / GaussGL2Z / SeventeenWitnesses along Route A) was not followed. The two bridge lemmas are instead proved by a direct, elementary classification after identifying ${R}^{2}$ with ℂ, where every isometry is `rot u b : z ↦ u·z + b` or `ref u b : z ↦ u·conj z + b` with ‖u‖ = 1.

| Submodule File | Role | Key Results |
| :---- | :---- | :---- |
| Submission/Plane.lean | Plane isometries and the predicate `IsPGroup` on sets of maps ℂ → ℂ | composition laws, translation subgroup `T` |
| Submission/Lattice.lean | Discrete rank-2 subgroups of ℂ | shortest vectors, `exists_basis`, `eq_lattice_of_cover`, reflection-adapted bases |
| Submission/Models.lean | The models `rotSet n L ∪ refSet n L v c`, affine conjugacy `SEquiv`, the type `WG` of 17 names | `std : WG → Set (ℂ → ℂ)`, `std_isPGroup`, `WG.card` |
| Submission/Structure.lean, Rotations.lean | Crystallographic restriction and common rotation centre | `rot_cases` (order 1, 2, 3, 4 or 6), `RotStr.equiv_rot`, `RotStr.equiv_ref` |
| Submission/Normalize.lean, Classify.lean | **Upper bound** | `classify : IsPGroup S → ∃ w : WG, SEquiv S (std w)` |
| Submission/Invariants.lean, Distinct.lean | **Lower bound** via nine conjugation invariants (half-turns, order 3, order 4, reflections, mirrors, essential glides, mirror pairs, mirrors through 3-fold centres) | `std_inj : SEquiv (std w) (std w') → w = w'` |
| Submission/Transfer.lean | Transfer to the spec's `CrystallographicGroup 2` | `toS_isPGroup`, `ofS`, `aff_iff`, `cls_injective`, `cls_surjective`, `count_eq : crystallographicCount 2 = 17` |

Submission.Bridge.finite\_and\_upper\_bound\_17 and Submission.Bridge.lower\_bound\_17 are then one-line consequences of `Transfer.finite_classes` and `Transfer.count_eq`. The lower bound does not rely on the invariant signatures of Section 3; their status is listed under "Status of Route A" in Section 2.

## **5\. Executing the Sandboxed Build and Paranoid Audit**

Fetch the Mathlib cache once on a network-connected step (`just cache`, i.e. `lake exe cache get`), then:

Bash  
\# 1\. Build the specification, the proof and the bridge  
just prove        \# lake build

\# 2\. Axioms of the final theorem  
just axioms       \# \#print axioms there\_are\_17\_wallpaper\_groups

\# 3\. Fresh kernel replay, then multi-kernel statement \+ axiom audit  
just audit        \# lake env leanchecker \--fresh Solution  
                  \# COMPARATOR\_BWRAP=scripts/comparator-bwrap lake comparator \--paranoid \--config config.json

\# 4\. Route A, separately: build, print the axioms of signature\_table, kernel-replay it  
just routea       \# lake build Submission.RouteA; lake env leanchecker Submission.RouteA.Table

Notes on the tools. The checker formerly installed separately as lean4checker ships with this toolchain as `leanchecker` and is reached through `lake env`. The comparator runs its build and its kernels inside its own `bwrap` sandbox; on NixOS that sandbox hides `dirname` and `git`, and scripts/comparator-bwrap restores them (on other systems it hands its arguments straight to `bwrap`). `leanchecker` in this toolchain crashes (exit 139) when given several module names at once or a module whose name is a prefix of other modules (such as `Submission`); `--fresh Solution`, which replays everything, is unaffected.

Current results on this machine: step 1 succeeds with the single intended `sorry` warning from Challenge.lean; step 2 prints propext, Classical.choice, Quot.sound; step 3 passes — `leanchecker --fresh Solution` exits 0, and the paranoid comparator reports that Lean (default and paranoid), lean4lean, nanoda, con-leche and con-ron all accept the solution. Step 4 also passes: Submission.RouteA builds with no warnings, `signature_table` depends only on the three permitted axioms, and `leanchecker Submission.RouteA.Table` exits 0. The build itself was run unsandboxed; to isolate it as well, wrap `lake build` in `bwrap --unshare-net` with the toolchain mounted read-only.

## **6\. Art-Historical & Formal-Aesthetics Payoff: From the Alhambra Debate to Certified Generative Media**

Integrating wallpaper\_groups\_17 with the modules in your *Artist's Models* notebook turns the eighty-year **Alhambra Debate** into a direct application of Buzzard's Question 1 (auditing the exact formal predicate in ChallengeDeps.lean):

> 1. **Polychrome Glaze Symmetry (ColorVerified/Types.lean & 02\_MetelliAlbersTransparency.lean):** Branko Grünbaum's 2006 critique showed that "all 17" Alhambra claims strip glaze color from *alicatado* tilework. Extending ChallengeDeps.lean with a color-permutation action on phantom-typed linear/encoded color spaces (Color s α from ColorVerified/) separates skeletal geometric symmetry (WallpaperId) from color-preserving magnetic/dichromatic subgroups.  
> 2. **Interlaced Strapwork vs. Flat Projections (16\_PoussinTemporalSheaf.lean & 18\_CubistNonAbelianSheaf.lean):** Contested Alhambra candidates for .pg and .pgg involve woven ribbons crossing *over* and *under* one another. Just as 16\_PoussinTemporalSheaf.lean models local consistency vs. global cocycle obstruction, over/under crossings lift planar ornament into ${R}^{2}\times \{+1,-1\}$ (classified by the **80 layer groups** rather than crystallographicCount 2 \= 17), making the 2D projection assumption explicit in the type signature.  
> 3. **Rule Stabilizer Quotienting & ProofWidgets4 Rendering (ArtStudio.lean & 15\_WangDistinguishingDepth.lean):** With WallpaperCatalog.generators now proved to generate the models (`generated`), each WallpaperId supplies a certified stabilizer group for compile-time shape-grammar quotienting ($Sym(A\rightarrow B)=Sym(A)\cap Sym(B)$) over exact algebraic coordinates $Q(\sqrt{2},\sqrt{3})$, and can render kernel-certified SVG tileworks directly inside Lean's infoview via the ProofWidgets4 pipeline in ArtStudio.lean—complementing the aperiodic Wang-tiling proofs in 15\_WangDistinguishingDepth.lean with the complete periodic symmetry taxonomy.