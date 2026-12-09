import Submission.Distinct
import Submission.RouteA.Restriction

/-!
# Catalog of the seventeen wallpaper groups, tied to the proved models

The catalog lists, for each group, integer generators in a lattice basis.  This file
interprets those generators as maps of `ℂ` (`LatticeGen.act`) and proves that, together
with the two basis translations, they generate exactly the standard model `Plane.std`
that the classification theorem uses (`generated`).
-/

namespace Submission

/-!
## Part 4: Catalog of the 17 Wallpaper Groups & Separating Invariant Proof
Encodes all 17 explicit lattice-basis generator specs (with half-integer shifts stored
as doubled integer pairs `(2 * tx, 2 * ty)`) alongside their group-theoretic invariant
signatures `(pointGroupOrder, hasPointOrder4, abelFreeRank, abelTorsion, ord2Cosets)`,
and proves in Lean's pure kernel that all 17 signatures are pairwise distinct.
-/
namespace WallpaperCatalog

open CrystallographicRestriction

inductive WallpaperId where
  | p1 | p2 | pm | pg | cm
  | pmm | pmg | pgg | cmm
  | p4 | p4m | p4g
  | p3 | p3m1 | p31m | p6 | p6m
  deriving DecidableEq, Repr

def allWallpapers : List WallpaperId :=
  [.p1, .p2, .pm, .pg, .cm, .pmm, .pmg, .pgg, .cmm,
   .p4, .p4m, .p4g, .p3, .p3m1, .p31m, .p6, .p6m]

/-- Lattice-basis generator `(M, (2*tx, 2*ty))` representing `x ↦ M x + (tx, ty)`. -/
structure LatticeGen where
  lin : Mat2Z
  twiceShift : Int × Int
  deriving DecidableEq, Repr

/-- Explicit lattice-coordinate generators modulo `ℤ²` for each of the 17 groups. -/
def generators : WallpaperId → List LatticeGen
  | .p1   => []
  | .p2   => [⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩]
  | .pm   => [⟨⟨1, 0, 0, -1⟩,  (0, 0)⟩]
  | .pg   => [⟨⟨1, 0, 0, -1⟩,  (1, 0)⟩]
  | .cm   => [⟨⟨0, 1, 1, 0⟩,   (0, 0)⟩]
  | .pmm  => [⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩, ⟨⟨1, 0, 0, -1⟩, (0, 0)⟩]
  | .pmg  => [⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩, ⟨⟨1, 0, 0, -1⟩, (1, 0)⟩]
  | .pgg  => [⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩, ⟨⟨1, 0, 0, -1⟩, (1, 1)⟩]
  | .cmm  => [⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩, ⟨⟨0, 1, 1, 0⟩,  (0, 0)⟩]
  | .p4   => [⟨⟨0, -1, 1, 0⟩,  (0, 0)⟩]
  | .p4m  => [⟨⟨0, -1, 1, 0⟩,  (0, 0)⟩, ⟨⟨1, 0, 0, -1⟩, (0, 0)⟩]
  | .p4g  => [⟨⟨0, -1, 1, 0⟩,  (0, 0)⟩, ⟨⟨1, 0, 0, -1⟩, (1, 1)⟩]
  | .p3   => [⟨⟨0, -1, 1, -1⟩, (0, 0)⟩]
  | .p3m1 => [⟨⟨0, -1, 1, -1⟩, (0, 0)⟩, ⟨⟨0, -1, -1, 0⟩, (0, 0)⟩]
  | .p31m => [⟨⟨0, -1, 1, -1⟩, (0, 0)⟩, ⟨⟨0, 1, 1, 0⟩,   (0, 0)⟩]
  | .p6   => [⟨⟨1, -1, 1, 0⟩,  (0, 0)⟩]
  | .p6m  => [⟨⟨1, -1, 1, 0⟩,  (0, 0)⟩, ⟨⟨0, 1, 1, 0⟩,   (0, 0)⟩]

/-- Isomorphism-invariant algebraic signature derived from characteristic `Λ ◁ G`:
    `(|G/Λ|, ∃ x ∈ G/Λ of order 4, rank(G^ab), invariantFactors(Tors(G^ab)), #ord2Cosets)`. -/
structure InvariantSignature where
  pointGroupOrder : Nat
  pointGroupHasOrder4 : Bool
  abelFreeRank : Nat
  abelTorsion : List Nat
  ord2Cosets : Nat
  deriving DecidableEq, Repr

def signature : WallpaperId → InvariantSignature
  | .p1   => ⟨1,  false, 2, [],          0⟩
  | .p2   => ⟨2,  false, 0, [2, 2, 2],   1⟩
  | .pm   => ⟨2,  false, 1, [2, 2],      1⟩
  | .pg   => ⟨2,  false, 1, [2],         0⟩
  | .cm   => ⟨2,  false, 1, [2],         1⟩
  | .pmm  => ⟨4,  false, 0, [2, 2, 2, 2], 3⟩
  | .pmg  => ⟨4,  false, 0, [2, 2, 2],   2⟩
  | .pgg  => ⟨4,  false, 0, [2, 4],      1⟩
  | .cmm  => ⟨4,  false, 0, [2, 2, 2],   3⟩
  | .p4   => ⟨4,  true,  0, [2, 4],      1⟩
  | .p4m  => ⟨8,  true,  0, [2, 2, 2],   5⟩
  | .p4g  => ⟨8,  true,  0, [2, 4],      3⟩
  | .p3   => ⟨3,  false, 0, [3, 3],      0⟩
  | .p3m1 => ⟨6,  false, 0, [2],         3⟩
  | .p31m => ⟨6,  false, 0, [6],         3⟩
  | .p6   => ⟨6,  false, 0, [6],         1⟩
  | .p6m  => ⟨12, false, 0, [2, 2],      7⟩

theorem allWallpapers_length : allWallpapers.length = 17 := by decide

/-- Pure-kernel proof certifying all `17 * 16 / 2 = 136` pairwise invariant separations. -/
theorem signatures_pairwise_distinct :
    (allWallpapers.map signature).Nodup := by
  decide


/-! ### Correspondence with the models of the classification -/

open Complex ComplexConjugate Submission.Plane Submission.Lattice

/-- The model of the classification named by a catalog entry. -/
def toWG : WallpaperId → WG
  | .p1 => .p1 | .p2 => .p2 | .pm => .pm | .pg => .pg | .cm => .cm
  | .pmm => .pmm | .pmg => .pmg | .pgg => .pgg | .cmm => .cmm
  | .p4 => .p4 | .p4m => .p4m | .p4g => .p4g
  | .p3 => .p3 | .p3m1 => .p3m1 | .p31m => .p31m | .p6 => .p6 | .p6m => .p6m

/-- Inverse of `toWG`. -/
def ofWG : WG → WallpaperId
  | .p1 => .p1 | .p2 => .p2 | .pm => .pm | .pg => .pg | .cm => .cm
  | .pmm => .pmm | .pmg => .pmg | .pgg => .pgg | .cmm => .cmm
  | .p4 => .p4 | .p4m => .p4m | .p4g => .p4g
  | .p3 => .p3 | .p3m1 => .p3m1 | .p31m => .p31m | .p6 => .p6 | .p6m => .p6m

/-- Catalog entries and models are in bijection. -/
def wgEquiv : WallpaperId ≃ WG where
  toFun := toWG
  invFun := ofWG
  left_inv := fun i => by cases i <;> rfl
  right_inv := fun w => by cases w <;> rfl

noncomputable section

/-- Second vector of the lattice basis `(1, τ)` in which the catalog matrices of an entry
are written: `I` for the square lattice, `e^{2πi/3} = ω - 1` for the hexagonal one. -/
def tau : WallpaperId → ℂ
  | .p3 | .p3m1 | .p31m | .p6 | .p6m => ω - 1
  | _ => I

/-- Coordinates of `z` in the real basis `(1, τ)`. -/
def cy (τ z : ℂ) : ℝ := z.im / τ.im
/-- Coordinates of `z` in the real basis `(1, τ)`. -/
def cx (τ z : ℂ) : ℝ := z.re - cy τ z * τ.re

lemma coord_eq {τ : ℂ} (hτ : τ.im ≠ 0) (z : ℂ) : z = (cx τ z : ℂ) + (cy τ z : ℂ) * τ := by
  apply Complex.ext
  · simp [cx]
  · simp [cy, div_mul_cancel₀ _ hτ]

/-- The real-affine map of `ℂ` whose matrix in the basis `(1, τ)` is `g.lin` and whose
translation part is `g.twiceShift / 2`. -/
def LatticeGen.act (τ : ℂ) (g : LatticeGen) : ℂ → ℂ := fun z =>
  ((g.lin.a * cx τ z + g.lin.b * cy τ z + g.twiceShift.1 / 2 : ℝ) : ℂ) +
    ((g.lin.c * cx τ z + g.lin.d * cy τ z + g.twiceShift.2 / 2 : ℝ) : ℂ) * τ

lemma act_eq_rot {τ : ℂ} (hτ : τ.im ≠ 0) (g : LatticeGen) (u b : ℂ)
    (h0 : b = (g.twiceShift.1 : ℂ) / 2 + (g.twiceShift.2 : ℂ) / 2 * τ)
    (h1 : u = g.lin.a + g.lin.c * τ) (h2 : u * τ = g.lin.b + g.lin.d * τ) :
    g.act τ = rot u b := by
  funext z
  have hz := coord_eq hτ z
  simp only [LatticeGen.act, rot_apply]
  conv_rhs => rw [hz]
  push_cast
  linear_combination (-(cx τ z : ℂ)) * h1 - (cy τ z : ℂ) * h2 - h0

lemma act_eq_ref {τ : ℂ} (hτ : τ.im ≠ 0) (g : LatticeGen) (u b : ℂ)
    (h0 : b = (g.twiceShift.1 : ℂ) / 2 + (g.twiceShift.2 : ℂ) / 2 * τ)
    (h1 : u = g.lin.a + g.lin.c * τ) (h2 : u * conj τ = g.lin.b + g.lin.d * τ) :
    g.act τ = ref u b := by
  funext z
  have hz := coord_eq hτ z
  simp only [LatticeGen.act, ref_apply]
  conv_rhs => rw [hz]
  simp only [map_add, map_mul, conj_ofReal]
  push_cast
  linear_combination (-(cx τ z : ℂ)) * h1 - (cy τ z : ℂ) * h2 - h0

lemma tau_hex_im : (ω - 1 : ℂ).im ≠ 0 := by simpa using ω_im_ne

lemma act_I_half : LatticeGen.act I ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩ = rot (-1) 0 :=
  act_eq_rot I_im_ne _ _ _ (by simp) (by simp) (by simp)

lemma act_I_quarter : LatticeGen.act I ⟨⟨0, -1, 1, 0⟩, (0, 0)⟩ = rot I 0 :=
  act_eq_rot I_im_ne _ _ _ (by simp) (by simp) (by simp)

lemma act_I_mirror (s t : ℤ) :
    LatticeGen.act I ⟨⟨1, 0, 0, -1⟩, (s, t)⟩ = ref 1 ((s : ℂ) / 2 + (t : ℂ) / 2 * I) :=
  act_eq_ref I_im_ne _ _ _ rfl (by simp) (by simp)

lemma act_I_swap : LatticeGen.act I ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩ = ref I 0 :=
  act_eq_ref I_im_ne _ _ _ (by simp) (by simp) (by simp)

lemma conj_tau_hex : conj (ω - 1 : ℂ) = -ω := by
  rw [map_sub, ω_conj, map_one]; ring

lemma act_h_third : LatticeGen.act (ω - 1) ⟨⟨0, -1, 1, -1⟩, (0, 0)⟩ = rot (ω - 1) 0 :=
  act_eq_rot tau_hex_im _ _ _ (by simp) (by simp) (by push_cast; linear_combination ω_sq)

lemma act_h_sixth : LatticeGen.act (ω - 1) ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩ = rot ω 0 :=
  act_eq_rot tau_hex_im _ _ _ (by simp) (by simp) (by push_cast; linear_combination ω_sq)

lemma act_h_negswap : LatticeGen.act (ω - 1) ⟨⟨0, -1, -1, 0⟩, (0, 0)⟩ = ref (1 - ω) 0 :=
  act_eq_ref tau_hex_im _ _ _ (by simp) (by simp)
    (by rw [conj_tau_hex]; push_cast; linear_combination ω_sq)

lemma act_h_swap : LatticeGen.act (ω - 1) ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩ = ref (ω - 1) 0 :=
  act_eq_ref tau_hex_im _ _ _ (by simp) (by simp)
    (by rw [conj_tau_hex]; push_cast; linear_combination -ω_sq)

/-! ### Generation -/

/-- Closure of a set of maps under composition. -/
inductive Gen (X : Set (ℂ → ℂ)) : (ℂ → ℂ) → Prop
  | base {f : ℂ → ℂ} : f ∈ X → Gen X f
  | comp {f g : ℂ → ℂ} : Gen X f → Gen X g → Gen X (f ∘ g)

/-- The generating set attached to a catalog entry: the translations by `±1`, `±τ` and the
catalog generators read in the basis `(1, τ)`. -/
def genSet (i : WallpaperId) : Set (ℂ → ℂ) :=
  {rot 1 1, rot 1 (-1), rot 1 (tau i), rot 1 (-tau i)} ∪
    {f | ∃ g ∈ generators i, f = g.act (tau i)}

section closure

variable {X : Set (ℂ → ℂ)}

lemma gen_int {a : ℂ} (h0 : Gen X (rot 1 0)) (h1 : Gen X (rot 1 a)) (h2 : Gen X (rot 1 (-a)))
    (m : ℤ) : Gen X (rot 1 (m * a)) := by
  induction m using Int.induction_on with
  | zero => simpa using h0
  | succ i ih =>
    have := Gen.comp h1 ih
    rw [rot_comp_rot] at this
    convert this using 2 <;> (push_cast; ring)
  | pred i ih =>
    have := Gen.comp h2 ih
    rw [rot_comp_rot] at this
    convert this using 2 <;> (push_cast; ring)

lemma gen_trans {τ : ℂ} (h1 : Gen X (rot 1 1)) (h1' : Gen X (rot 1 (-1)))
    (hτ : Gen X (rot 1 τ)) (hτ' : Gen X (rot 1 (-τ))) (m k : ℤ) :
    Gen X (rot 1 (m + k * τ)) := by
  have h0 : Gen X (rot 1 0) := by
    have := Gen.comp h1 h1'
    rw [rot_comp_rot] at this
    convert this using 2 <;> ring
  have a := gen_int h0 h1 h1' m
  have b := gen_int h0 hτ hτ' k
  have := Gen.comp a b
  rw [rot_comp_rot] at this
  convert this using 2 <;> ring

lemma gen_pow {ζ : ℂ} (h : Gen X (rot ζ 0)) (j : ℕ) : Gen X (rot (ζ ^ (j + 1)) 0) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have := Gen.comp h ih
    rw [rot_comp_rot] at this
    convert this using 2 <;> ring

/-- A set of elements of a model that produces its translations, its rotations about the
origin and its reflection generates the model. -/
theorem gen_model {n : ℕ} {L : AddSubgroup ℂ} (hB : Base n L) (r : Option (ℂ × ℂ))
    (hV : ∀ v c, r = some (v, c) → Valid n L v c)
    (hsub : X ⊆ mdl n L r)
    (htr : ∀ b ∈ L, Gen X (rot 1 b))
    (hrot : ∀ u : ℂ, u ^ n = 1 → Gen X (rot u 0))
    (href : ∀ v c, r = some (v, c) → Gen X (ref v c)) :
    {f | Gen X f} = mdl n L r := by
  have hP := mdl_isPGroup hB r hV
  have hR : ∀ f ∈ rotSet n L, Gen X f := by
    rintro f ⟨u, b, hu, hb, rfl⟩
    have := Gen.comp (htr b hb) (hrot u hu)
    rw [rot_comp_rot] at this
    convert this using 2 <;> ring
  apply Set.Subset.antisymm
  · intro f hf
    induction hf with
    | base h => exact hsub h
    | comp _ _ ih1 ih2 => exact hP.mul _ ih1 _ ih2
  · rcases r with _ | ⟨v, c⟩
    · exact hR
    · rintro f (hf | ⟨u, b, hu, hb, rfl⟩)
      · exact hR f hf
      · have := Gen.comp (hR _ ⟨u, b, hu, hb, rfl⟩) (href v c rfl)
        rw [rot_comp_ref] at this
        exact this

end closure

/-! ### The catalog generators generate the models -/

lemma neg1_sq : (-1 : ℂ) ^ 2 = 1 := by norm_num
lemma neg1_p4 : (-1 : ℂ) ^ 4 = 1 := by norm_num
lemma I_p4 : (I : ℂ) ^ 4 = 1 := I_pow_four
lemma t3 : (ω - 1 : ℂ) ^ 3 = 1 := by linear_combination (ω - 2) * ω_sq
lemma w6 : (ω : ℂ) ^ 6 = 1 := by linear_combination (ω ^ 3 - 1) * (ω + 1) * ω_sq
lemma t6 : (ω - 1 : ℂ) ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, t3, one_pow]
lemma nw3 : (-ω : ℂ) ^ 3 = 1 := by linear_combination (-(ω + 1)) * ω_sq
lemma nw6 : (-ω : ℂ) ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, nw3, one_pow]

section rots

variable {X : Set (ℂ → ℂ)}

lemma rots1 (h0 : Gen X (rot 1 0)) : ∀ u : ℂ, u ^ 1 = 1 → Gen X (rot u 0) := by
  intro u hu; rw [pow_one] at hu; rwa [hu]

lemma rots2 (h : Gen X (rot (-1) 0)) (h0 : Gen X (rot 1 0)) :
    ∀ u : ℂ, u ^ 2 = 1 → Gen X (rot u 0) := by
  intro u hu; rcases pow_two_eq_one hu with rfl | rfl <;> assumption

lemma rots4 (h : Gen X (rot I 0)) (h0 : Gen X (rot 1 0)) :
    ∀ u : ℂ, u ^ 4 = 1 → Gen X (rot u 0) := by
  intro u hu
  rcases pow_four_eq_one hu with rfl | rfl | rfl | rfl
  · exact h0
  · convert gen_pow h 1 using 2; linear_combination -I_sq
  · exact h
  · convert gen_pow h 2 using 2; linear_combination (-I) * I_sq

lemma rots3 (h : Gen X (rot (ω - 1) 0)) (h0 : Gen X (rot 1 0)) :
    ∀ u : ℂ, u ^ 3 = 1 → Gen X (rot u 0) := by
  intro u hu
  rcases pow_three_eq_one hu with rfl | rfl | rfl
  · exact h0
  · convert gen_pow h 1 using 2; linear_combination -ω_sq
  · exact h

lemma rots6 (h : Gen X (rot ω 0)) (h0 : Gen X (rot 1 0)) :
    ∀ u : ℂ, u ^ 6 = 1 → Gen X (rot u 0) := by
  intro u hu
  rcases pow_six_eq_one hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · convert gen_pow h 2 using 2; linear_combination (-(ω + 1)) * ω_sq
  · exact h
  · convert gen_pow h 4 using 2; linear_combination (-(ω ^ 3 + ω ^ 2 - 1)) * ω_sq
  · convert gen_pow h 3 using 2; linear_combination (-(ω * (ω + 1))) * ω_sq
  · convert gen_pow h 1 using 2; linear_combination -ω_sq

end rots

lemma gen_act {i : WallpaperId} {g : LatticeGen} (hg : g ∈ generators i) {f : ℂ → ℂ}
    (hf : g.act (tau i) = f) : Gen (genSet i) f :=
  hf ▸ Gen.base (Or.inr ⟨g, hg, rfl⟩)

/-- Uniform part of `generated`. -/
theorem generated_of (i : WallpaperId)
    (hA : ∀ g ∈ generators i, g.act (tau i) ∈ std (toWG i))
    (hrot : Gen (genSet i) (rot 1 0) →
      ∀ u : ℂ, u ^ (toWG i).n = 1 → Gen (genSet i) (rot u 0))
    (href : (∀ u : ℂ, u ^ (toWG i).n = 1 → Gen (genSet i) (rot u 0)) →
      ∀ v c, (toWG i).r = some (v, c) → Gen (genSet i) (ref v c)) :
    {f | Gen (genSet i) f} = std (toWG i) := by
  have h1 : Gen (genSet i) (rot 1 1) := .base (by simp [genSet])
  have h1' : Gen (genSet i) (rot 1 (-1)) := .base (by simp [genSet])
  have hτ : Gen (genSet i) (rot 1 (tau i)) := .base (by simp [genSet])
  have hτ' : Gen (genSet i) (rot 1 (-tau i)) := .base (by simp [genSet])
  have htr : ∀ b ∈ (toWG i).L, Gen (genSet i) (rot 1 b) := by
    intro b hb
    have key : ∃ m k : ℤ, b = m + k * tau i := by
      cases i <;> obtain ⟨m, k, rfl⟩ := hb <;>
        first
          | exact ⟨m, k, rfl⟩
          | exact ⟨m + k, k, by simp only [tau]; push_cast; ring⟩
    obtain ⟨m, k, rfl⟩ := key
    exact gen_trans h1 h1' hτ hτ' m k
  have h0 := htr 0 (zero_mem _)
  have hT : ∀ b ∈ (toWG i).L, rot 1 b ∈ std (toWG i) :=
    fun b hb => (rot_mem_std _).mpr ⟨one_pow _, hb⟩
  have h1L : (1 : ℂ) ∈ (toWG i).L := by cases i <;> exact one_mem_latt _
  have hτL : tau i ∈ (toWG i).L := by
    cases i <;> first
      | exact tau_mem_latt _
      | exact ⟨-1, 1, by simp only [tau]; push_cast; ring⟩
  have hsub : genSet i ⊆ std (toWG i) := by
    rintro f (hf | ⟨g, hg, rfl⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [hT _ h1L, hT _ (neg_mem h1L), hT _ hτL, hT _ (neg_mem hτL)]
    · exact hA g hg
  exact gen_model (std_base _) _ (std_valid _) hsub htr (hrot h0) (href (hrot h0))

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
/-- **The catalog is the list of models.**  For each catalog entry, the translations by the
basis vectors `1`, `τ` and the catalog's integer generators, read in the basis `(1, τ)`,
generate exactly the standard model used in the classification. -/
theorem generated (i : WallpaperId) : {f | Gen (genSet i) f} = std (toWG i) := by
  cases i
  case p1 =>
    refine generated_of _ ?_ rots1 (fun hr v c h => ?_)
    · intro g hg
      simp [generators] at hg
    · simp [toWG, WG.r] at h
  case p2 =>
    have gR := gen_act (i := .p2) (g := ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩) (by simp [generators]) act_I_half
    refine generated_of _ ?_ (rots2 gR) (fun hr v c h => ?_)
    · intro g hg
      simp only [generators, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg
      change LatticeGen.act (I) _ ∈ _
      rw [act_I_half]
      exact (rot_mem_std _).mpr ⟨neg1_sq, zero_mem _⟩
    · simp [toWG, WG.r] at h
  case pm =>
    have gS := gen_act (i := .pm) (g := ⟨⟨1, 0, 0, -1⟩, (0, 0)⟩) (by simp [generators]) (act_I_mirror 0 0)
    refine generated_of _ ?_ rots1 (fun hr v c h => ?_)
    · intro g hg
      simp only [generators, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg
      change LatticeGen.act (I) _ ∈ _
      rw [show LatticeGen.act (I) ⟨⟨1, 0, 0, -1⟩, (0, 0)⟩ = _ from (act_I_mirror 0 0)]
      exact (ref_mem_std (w := toWG .pm) (v := 1) (c := 0) rfl).mpr
        ⟨1, 0, one_pow _, zero_mem _, by first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp, by first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp⟩
    · simp only [toWG, WG.r, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      convert gS using 2; first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp
  case pg =>
    have gS := gen_act (i := .pg) (g := ⟨⟨1, 0, 0, -1⟩, (1, 0)⟩) (by simp [generators]) (act_I_mirror 1 0)
    refine generated_of _ ?_ rots1 (fun hr v c h => ?_)
    · intro g hg
      simp only [generators, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg
      change LatticeGen.act (I) _ ∈ _
      rw [show LatticeGen.act (I) ⟨⟨1, 0, 0, -1⟩, (1, 0)⟩ = _ from (act_I_mirror 1 0)]
      exact (ref_mem_std (w := toWG .pg) (v := 1) (c := 1 / 2) rfl).mpr
        ⟨1, 0, one_pow _, zero_mem _, by first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp, by first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp⟩
    · simp only [toWG, WG.r, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      convert gS using 2; first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp
  case cm =>
    have gS := gen_act (i := .cm) (g := ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩) (by simp [generators]) act_I_swap
    refine generated_of _ ?_ rots1 (fun hr v c h => ?_)
    · intro g hg
      simp only [generators, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg
      change LatticeGen.act (I) _ ∈ _
      rw [show LatticeGen.act (I) ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩ = _ from act_I_swap]
      exact (ref_mem_std (w := toWG .cm) (v := I) (c := 0) rfl).mpr
        ⟨1, 0, one_pow _, zero_mem _, by first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp, by first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp⟩
    · simp only [toWG, WG.r, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      convert gS using 2 <;> first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp
  case pmm =>
    have gR := gen_act (i := .pmm) (g := ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩) (by simp [generators]) act_I_half
    have gS := gen_act (i := .pmm) (g := ⟨⟨1, 0, 0, -1⟩, (0, 0)⟩) (by simp [generators]) (act_I_mirror 0 0)
    refine generated_of _ ?_ (rots2 gR) (fun hr v c h => ?_)
    · intro g hg
      simp only [generators, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · change LatticeGen.act (I) _ ∈ _
        rw [act_I_half]
        exact (rot_mem_std _).mpr ⟨neg1_sq, zero_mem _⟩
      · change LatticeGen.act (I) _ ∈ _
        rw [show LatticeGen.act (I) ⟨⟨1, 0, 0, -1⟩, (0, 0)⟩ = _ from (act_I_mirror 0 0)]
        exact (ref_mem_std (w := toWG .pmm) (v := 1) (c := 0) rfl).mpr
          ⟨1, 0, one_pow _, zero_mem _, by first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp, by first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp⟩
    · simp only [toWG, WG.r, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      convert gS using 2; first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp
  case pmg =>
    have gR := gen_act (i := .pmg) (g := ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩) (by simp [generators]) act_I_half
    have gS := gen_act (i := .pmg) (g := ⟨⟨1, 0, 0, -1⟩, (1, 0)⟩) (by simp [generators]) (act_I_mirror 1 0)
    refine generated_of _ ?_ (rots2 gR) (fun hr v c h => ?_)
    · intro g hg
      simp only [generators, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · change LatticeGen.act (I) _ ∈ _
        rw [act_I_half]
        exact (rot_mem_std _).mpr ⟨neg1_sq, zero_mem _⟩
      · change LatticeGen.act (I) _ ∈ _
        rw [show LatticeGen.act (I) ⟨⟨1, 0, 0, -1⟩, (1, 0)⟩ = _ from (act_I_mirror 1 0)]
        exact (ref_mem_std (w := toWG .pmg) (v := 1) (c := 1 / 2) rfl).mpr
          ⟨1, 0, one_pow _, zero_mem _, by first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp, by first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp⟩
    · simp only [toWG, WG.r, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      convert gS using 2; first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp
  case pgg =>
    have gR := gen_act (i := .pgg) (g := ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩) (by simp [generators]) act_I_half
    have gS := gen_act (i := .pgg) (g := ⟨⟨1, 0, 0, -1⟩, (1, 1)⟩) (by simp [generators]) (act_I_mirror 1 1)
    refine generated_of _ ?_ (rots2 gR) (fun hr v c h => ?_)
    · intro g hg
      simp only [generators, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · change LatticeGen.act (I) _ ∈ _
        rw [act_I_half]
        exact (rot_mem_std _).mpr ⟨neg1_sq, zero_mem _⟩
      · change LatticeGen.act (I) _ ∈ _
        rw [show LatticeGen.act (I) ⟨⟨1, 0, 0, -1⟩, (1, 1)⟩ = _ from (act_I_mirror 1 1)]
        exact (ref_mem_std (w := toWG .pgg) (v := 1) (c := (1 + I) / 2) rfl).mpr
          ⟨1, 0, one_pow _, zero_mem _, by first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp, by first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp⟩
    · simp only [toWG, WG.r, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      convert gS using 2; first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp
  case cmm =>
    have gR := gen_act (i := .cmm) (g := ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩) (by simp [generators]) act_I_half
    have gS := gen_act (i := .cmm) (g := ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩) (by simp [generators]) act_I_swap
    refine generated_of _ ?_ (rots2 gR) (fun hr v c h => ?_)
    · intro g hg
      simp only [generators, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · change LatticeGen.act (I) _ ∈ _
        rw [act_I_half]
        exact (rot_mem_std _).mpr ⟨neg1_sq, zero_mem _⟩
      · change LatticeGen.act (I) _ ∈ _
        rw [show LatticeGen.act (I) ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩ = _ from act_I_swap]
        exact (ref_mem_std (w := toWG .cmm) (v := I) (c := 0) rfl).mpr
          ⟨1, 0, one_pow _, zero_mem _, by first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp, by first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp⟩
    · simp only [toWG, WG.r, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      convert gS using 2 <;> first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp
  case p4 =>
    have gR := gen_act (i := .p4) (g := ⟨⟨0, -1, 1, 0⟩, (0, 0)⟩) (by simp [generators]) act_I_quarter
    refine generated_of _ ?_ (rots4 gR) (fun hr v c h => ?_)
    · intro g hg
      simp only [generators, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg
      change LatticeGen.act (I) _ ∈ _
      rw [act_I_quarter]
      exact (rot_mem_std _).mpr ⟨I_p4, zero_mem _⟩
    · simp [toWG, WG.r] at h
  case p4m =>
    have gR := gen_act (i := .p4m) (g := ⟨⟨0, -1, 1, 0⟩, (0, 0)⟩) (by simp [generators]) act_I_quarter
    have gS := gen_act (i := .p4m) (g := ⟨⟨1, 0, 0, -1⟩, (0, 0)⟩) (by simp [generators]) (act_I_mirror 0 0)
    refine generated_of _ ?_ (rots4 gR) (fun hr v c h => ?_)
    · intro g hg
      simp only [generators, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · change LatticeGen.act (I) _ ∈ _
        rw [act_I_quarter]
        exact (rot_mem_std _).mpr ⟨I_p4, zero_mem _⟩
      · change LatticeGen.act (I) _ ∈ _
        rw [show LatticeGen.act (I) ⟨⟨1, 0, 0, -1⟩, (0, 0)⟩ = _ from (act_I_mirror 0 0)]
        exact (ref_mem_std (w := toWG .p4m) (v := 1) (c := 0) rfl).mpr
          ⟨1, 0, one_pow _, zero_mem _, by first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp, by first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp⟩
    · simp only [toWG, WG.r, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      convert gS using 2; first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp
  case p4g =>
    have gR := gen_act (i := .p4g) (g := ⟨⟨0, -1, 1, 0⟩, (0, 0)⟩) (by simp [generators]) act_I_quarter
    have gS := gen_act (i := .p4g) (g := ⟨⟨1, 0, 0, -1⟩, (1, 1)⟩) (by simp [generators]) (act_I_mirror 1 1)
    refine generated_of _ ?_ (rots4 gR) (fun hr v c h => ?_)
    · intro g hg
      simp only [generators, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · change LatticeGen.act (I) _ ∈ _
        rw [act_I_quarter]
        exact (rot_mem_std _).mpr ⟨I_p4, zero_mem _⟩
      · change LatticeGen.act (I) _ ∈ _
        rw [show LatticeGen.act (I) ⟨⟨1, 0, 0, -1⟩, (1, 1)⟩ = _ from (act_I_mirror 1 1)]
        exact (ref_mem_std (w := toWG .p4g) (v := 1) (c := (1 + I) / 2) rfl).mpr
          ⟨1, 0, one_pow _, zero_mem _, by first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp, by first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp⟩
    · simp only [toWG, WG.r, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      convert gS using 2; first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp
  case p3 =>
    have gR := gen_act (i := .p3) (g := ⟨⟨0, -1, 1, -1⟩, (0, 0)⟩) (by simp [generators]) act_h_third
    refine generated_of _ ?_ (rots3 gR) (fun hr v c h => ?_)
    · intro g hg
      simp only [generators, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg
      change LatticeGen.act (ω - 1) _ ∈ _
      rw [act_h_third]
      exact (rot_mem_std _).mpr ⟨t3, zero_mem _⟩
    · simp [toWG, WG.r] at h
  case p3m1 =>
    have gR := gen_act (i := .p3m1) (g := ⟨⟨0, -1, 1, -1⟩, (0, 0)⟩) (by simp [generators]) act_h_third
    have gS := gen_act (i := .p3m1) (g := ⟨⟨0, -1, -1, 0⟩, (0, 0)⟩) (by simp [generators]) act_h_negswap
    refine generated_of _ ?_ (rots3 gR) (fun hr v c h => ?_)
    · intro g hg
      simp only [generators, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · change LatticeGen.act (ω - 1) _ ∈ _
        rw [act_h_third]
        exact (rot_mem_std _).mpr ⟨t3, zero_mem _⟩
      · change LatticeGen.act (ω - 1) _ ∈ _
        rw [show LatticeGen.act (ω - 1) ⟨⟨0, -1, -1, 0⟩, (0, 0)⟩ = _ from act_h_negswap]
        exact (ref_mem_std (w := toWG .p3m1) (v := -1) (c := 0) rfl).mpr
          ⟨ω - 1, 0, t3, zero_mem _, by first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp, by first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp⟩
    · simp only [toWG, WG.r, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Gen.comp (hr (-ω) nw3) gS
      rw [rot_comp_ref] at this
      convert this using 2 <;> first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp
  case p31m =>
    have gR := gen_act (i := .p31m) (g := ⟨⟨0, -1, 1, -1⟩, (0, 0)⟩) (by simp [generators]) act_h_third
    have gS := gen_act (i := .p31m) (g := ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩) (by simp [generators]) act_h_swap
    refine generated_of _ ?_ (rots3 gR) (fun hr v c h => ?_)
    · intro g hg
      simp only [generators, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · change LatticeGen.act (ω - 1) _ ∈ _
        rw [act_h_third]
        exact (rot_mem_std _).mpr ⟨t3, zero_mem _⟩
      · change LatticeGen.act (ω - 1) _ ∈ _
        rw [show LatticeGen.act (ω - 1) ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩ = _ from act_h_swap]
        exact (ref_mem_std (w := toWG .p31m) (v := 1) (c := 0) rfl).mpr
          ⟨ω - 1, 0, t3, zero_mem _, by first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp, by first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp⟩
    · simp only [toWG, WG.r, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Gen.comp (hr (-ω) nw3) gS
      rw [rot_comp_ref] at this
      convert this using 2 <;> first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp
  case p6 =>
    have gR := gen_act (i := .p6) (g := ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩) (by simp [generators]) act_h_sixth
    refine generated_of _ ?_ (rots6 gR) (fun hr v c h => ?_)
    · intro g hg
      simp only [generators, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg
      change LatticeGen.act (ω - 1) _ ∈ _
      rw [act_h_sixth]
      exact (rot_mem_std _).mpr ⟨w6, zero_mem _⟩
    · simp [toWG, WG.r] at h
  case p6m =>
    have gR := gen_act (i := .p6m) (g := ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩) (by simp [generators]) act_h_sixth
    have gS := gen_act (i := .p6m) (g := ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩) (by simp [generators]) act_h_swap
    refine generated_of _ ?_ (rots6 gR) (fun hr v c h => ?_)
    · intro g hg
      simp only [generators, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · change LatticeGen.act (ω - 1) _ ∈ _
        rw [act_h_sixth]
        exact (rot_mem_std _).mpr ⟨w6, zero_mem _⟩
      · change LatticeGen.act (ω - 1) _ ∈ _
        rw [show LatticeGen.act (ω - 1) ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩ = _ from act_h_swap]
        exact (ref_mem_std (w := toWG .p6m) (v := 1) (c := 0) rfl).mpr
          ⟨ω - 1, 0, t6, zero_mem _, by first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp, by first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp⟩
    · simp only [toWG, WG.r, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Gen.comp (hr (-ω) nw6) gS
      rw [rot_comp_ref] at this
      convert this using 2 <;> first | (push_cast; ring1) | (push_cast; linear_combination ω_sq) | (push_cast; linear_combination -ω_sq) | simp

end

end WallpaperCatalog

end Submission
