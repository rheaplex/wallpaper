import Mathlib

/-!
# Plane isometry groups in complex coordinates

Every isometry of the Euclidean plane is `z ↦ u * z + b` or `z ↦ u * conj z + b` with
`‖u‖ = 1`.  This file sets up the purely complex-analytic model in which the
classification of wallpaper groups is carried out.
-/

namespace Submission.Plane

open Complex ComplexConjugate

noncomputable section

/-- Orientation-preserving similarity `z ↦ u * z + b`. -/
def rot (u b : ℂ) : ℂ → ℂ := fun z => u * z + b

/-- Orientation-reversing similarity `z ↦ u * conj z + b`. -/
def ref (u b : ℂ) : ℂ → ℂ := fun z => u * conj z + b

@[simp] lemma rot_apply (u b z : ℂ) : rot u b z = u * z + b := rfl
@[simp] lemma ref_apply (u b z : ℂ) : ref u b z = u * conj z + b := rfl

lemma rot_comp_rot (u b v c : ℂ) : rot u b ∘ rot v c = rot (u * v) (u * c + b) := by
  funext z; simp; ring

lemma rot_comp_ref (u b v c : ℂ) : rot u b ∘ ref v c = ref (u * v) (u * c + b) := by
  funext z; simp; ring

lemma ref_comp_rot (u b v c : ℂ) :
    ref u b ∘ rot v c = ref (u * conj v) (u * conj c + b) := by
  funext z; simp; ring

lemma ref_comp_ref (u b v c : ℂ) :
    ref u b ∘ ref v c = rot (u * conj v) (u * conj c + b) := by
  funext z; simp; ring

lemma rot_one_zero : rot 1 0 = id := by funext z; simp

lemma rot_inj {u b v c : ℂ} (h : rot u b = rot v c) : u = v ∧ b = c := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [rot_apply, mul_zero, zero_add, mul_one] at h0 h1
  subst h0
  exact ⟨by simpa using h1, rfl⟩

lemma ref_inj {u b v c : ℂ} (h : ref u b = ref v c) : u = v ∧ b = c := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [ref_apply, map_zero, mul_zero, zero_add, map_one, mul_one] at h0 h1
  subst h0
  exact ⟨by simpa using h1, rfl⟩

lemma rot_eq_ref {u b v c : ℂ} (h : rot u b = ref v c) : u = 0 ∧ v = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have hI := congrFun h I
  simp only [rot_apply, ref_apply, map_zero, mul_zero, zero_add, map_one, mul_one,
    conj_I] at h0 h1 hI
  subst h0
  have huv : u = v := by simpa using h1
  subst huv
  have h2 : u * I = 0 := by
    have : u * I = -(u * I) := by
      have := add_right_cancel hI
      simpa using this
    linear_combination (1/2 : ℂ) * this
  have : u = 0 := by simpa using h2
  exact ⟨this, this⟩

lemma rot_ne_ref {u b v c : ℂ} (hu : u ≠ 0) : rot u b ≠ ref v c :=
  fun h => hu (rot_eq_ref h).1

lemma mul_conj_of_norm_one {u : ℂ} (h : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; simp

lemma conj_mul_of_norm_one {u : ℂ} (h : ‖u‖ = 1) : conj u * u = 1 := by
  rw [mul_comm]; exact mul_conj_of_norm_one h

lemma ne_zero_of_norm_one {u : ℂ} (h : ‖u‖ = 1) : u ≠ 0 := by
  intro h0; rw [h0] at h; simp at h

lemma rot_injective {u : ℂ} (hu : u ≠ 0) (b : ℂ) : Function.Injective (rot u b) := by
  intro x y h
  simp only [rot_apply] at h
  exact mul_left_cancel₀ hu (add_right_cancel h)

lemma ref_injective {u : ℂ} (hu : u ≠ 0) (b : ℂ) : Function.Injective (ref u b) := by
  intro x y h
  simp only [ref_apply] at h
  exact (starRingEnd ℂ).injective (mul_left_cancel₀ hu (add_right_cancel h))

/-- A wallpaper group in complex coordinates: a set of plane isometries closed under
composition and inverse, properly discontinuous, with two independent translations. -/
structure IsPGroup (S : Set (ℂ → ℂ)) : Prop where
  form : ∀ f ∈ S, ∃ u b : ℂ, ‖u‖ = 1 ∧ (f = rot u b ∨ f = ref u b)
  one : rot 1 0 ∈ S
  mul : ∀ f ∈ S, ∀ g ∈ S, f ∘ g ∈ S
  inv : ∀ f ∈ S, ∃ g ∈ S, f ∘ g = id
  pd : ∀ r : ℝ, {f | f ∈ S ∧ ‖f 0‖ ≤ r}.Finite
  rank : ∃ a b : ℂ, rot 1 a ∈ S ∧ rot 1 b ∈ S ∧ (conj a * b).im ≠ 0

namespace IsPGroup

variable {S : Set (ℂ → ℂ)} (hS : IsPGroup S)
include hS

lemma norm_of_rot {u b : ℂ} (h : rot u b ∈ S) : ‖u‖ = 1 := by
  obtain ⟨u', b', hu', h' | h'⟩ := hS.form _ h
  · rw [(rot_inj h').1]; exact hu'
  · exact absurd (rot_eq_ref h').2 (ne_zero_of_norm_one hu')

lemma norm_of_ref {u b : ℂ} (h : ref u b ∈ S) : ‖u‖ = 1 := by
  obtain ⟨u', b', hu', h' | h'⟩ := hS.form _ h
  · exact absurd (rot_eq_ref h'.symm).1 (ne_zero_of_norm_one hu')
  · rw [(ref_inj h').1]; exact hu'

lemma rot_inv {u b : ℂ} (h : rot u b ∈ S) : rot (conj u) (-(conj u * b)) ∈ S := by
  have hu := hS.norm_of_rot h
  obtain ⟨g, hg, hfg⟩ := hS.inv _ h
  have e : rot u b ∘ rot (conj u) (-(conj u * b)) = id := by
    rw [rot_comp_rot, mul_conj_of_norm_one hu, ← rot_one_zero]
    congr 1
    linear_combination (-b) * mul_conj_of_norm_one hu
  have : g = rot (conj u) (-(conj u * b)) := by
    funext z
    apply rot_injective (ne_zero_of_norm_one hu) b
    exact (congrFun hfg z).trans (congrFun e z).symm
  rwa [← this]

lemma ref_inv {u b : ℂ} (h : ref u b ∈ S) : ref u (-(u * conj b)) ∈ S := by
  have hu := hS.norm_of_ref h
  obtain ⟨g, hg, hfg⟩ := hS.inv _ h
  have e : ref u b ∘ ref u (-(u * conj b)) = id := by
    rw [ref_comp_ref, mul_conj_of_norm_one hu, ← rot_one_zero]
    congr 1
    simp only [map_neg, map_mul, conj_conj]
    linear_combination (-b) * mul_conj_of_norm_one hu
  have : g = ref u (-(u * conj b)) := by
    funext z
    apply ref_injective (ne_zero_of_norm_one hu) b
    exact (congrFun hfg z).trans (congrFun e z).symm
  rwa [← this]

/-- The translation lattice of a plane group. -/
def T : AddSubgroup ℂ where
  carrier := {t | rot 1 t ∈ S}
  zero_mem' := hS.one
  add_mem' := by
    intro a b ha hb
    have := hS.mul _ ha _ hb
    rw [rot_comp_rot] at this
    simpa [add_comm] using this
  neg_mem' := by
    intro a ha
    have := hS.rot_inv ha
    simpa using this

lemma mem_T {t : ℂ} : t ∈ hS.T ↔ rot 1 t ∈ S := Iff.rfl

lemma rot_add {u b t : ℂ} (h : rot u b ∈ S) (ht : t ∈ hS.T) : rot u (b + t) ∈ S := by
  have := hS.mul _ ht _ h
  rw [rot_comp_rot] at this
  simpa [add_comm] using this

lemma ref_add {u b t : ℂ} (h : ref u b ∈ S) (ht : t ∈ hS.T) : ref u (b + t) ∈ S := by
  have := hS.mul _ ht _ h
  rw [rot_comp_ref] at this
  simpa [add_comm] using this

lemma rot_sub_mem {u b b' : ℂ} (h : rot u b ∈ S) (h' : rot u b' ∈ S) : b' - b ∈ hS.T := by
  have hu := hS.norm_of_rot h
  have := hS.mul _ h' _ (hS.rot_inv h)
  rw [rot_comp_rot, mul_conj_of_norm_one hu] at this
  have e : u * -(conj u * b) + b' = b' - b := by
    linear_combination (-b) * mul_conj_of_norm_one hu
  rwa [e] at this

lemma ref_sub_mem {u b b' : ℂ} (h : ref u b ∈ S) (h' : ref u b' ∈ S) : b' - b ∈ hS.T := by
  have hu := hS.norm_of_ref h
  have := hS.mul _ h' _ (hS.ref_inv h)
  rw [ref_comp_ref, mul_conj_of_norm_one hu] at this
  have e : u * conj (-(u * conj b)) + b' = b' - b := by
    simp only [map_neg, map_mul, conj_conj]
    linear_combination (-b) * mul_conj_of_norm_one hu
  rwa [e] at this

lemma rot_smul_T {u b t : ℂ} (h : rot u b ∈ S) (ht : t ∈ hS.T) : u * t ∈ hS.T := by
  have h1 := hS.mul _ h _ ht
  rw [rot_comp_rot, mul_one] at h1
  have := hS.rot_sub_mem h h1
  simpa using this

lemma ref_smul_T {u b t : ℂ} (h : ref u b ∈ S) (ht : t ∈ hS.T) : u * conj t ∈ hS.T := by
  have h1 := hS.mul _ h _ ht
  rw [ref_comp_rot, map_one, mul_one] at h1
  have := hS.ref_sub_mem h h1
  simpa using this

lemma T_discrete (r : ℝ) : {t : ℂ | t ∈ hS.T ∧ ‖t‖ ≤ r}.Finite := by
  have h := (hS.pd r).image (fun f : ℂ → ℂ => f 0)
  refine h.subset ?_
  rintro t ⟨ht, htr⟩
  exact ⟨rot 1 t, ⟨ht, by simpa using htr⟩, by simp⟩

lemma T_rank : ∃ a b : ℂ, a ∈ hS.T ∧ b ∈ hS.T ∧ (conj a * b).im ≠ 0 := hS.rank

end IsPGroup

end

end Submission.Plane
