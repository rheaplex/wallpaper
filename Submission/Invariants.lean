import Submission.Classify

/-!
# Conjugation invariants of sets of plane maps
-/

namespace Submission.Plane

open Complex ComplexConjugate Submission.Lattice

noncomputable section

/-- `f` is a translation. -/
def IsTr (f : ℂ → ℂ) : Prop := ∃ t, ∀ z, f z = z + t
/-- `f` is a half-turn. -/
def IsHalf (f : ℂ → ℂ) : Prop := ∃ p, ∀ z, f z + z = p
/-- `f` is of reflection type. -/
def Op (f : ℂ → ℂ) : Prop := ¬IsTr f ∧ IsTr (f ∘ f) ∧ ¬IsHalf f
/-- `f` is a mirror. -/
def Mir (f : ℂ → ℂ) : Prop := Op f ∧ f ∘ f = id

/-- Conjugation of a self-map by an affine bijection. -/
def cj (φ : ℂ ≃ᵃ[ℝ] ℂ) (f : ℂ → ℂ) : ℂ → ℂ := fun z => φ (f (φ.symm z))

section cj
variable (φ : ℂ ≃ᵃ[ℝ] ℂ)

lemma aff_apply (x : ℂ) : φ x = φ.linear x + φ 0 := by
  have := φ.map_vadd 0 x
  simpa using this

@[simp] lemma cj_comp (f g : ℂ → ℂ) : cj φ f ∘ cj φ g = cj φ (f ∘ g) := by
  funext z; simp [cj]

lemma cj_symm (f : ℂ → ℂ) : cj φ.symm (cj φ f) = f := by
  funext z; simp [cj]

@[simp] lemma cj_inj {f g : ℂ → ℂ} : cj φ f = cj φ g ↔ f = g := by
  constructor
  · intro h
    have := congrArg (cj φ.symm) h
    rwa [cj_symm, cj_symm] at this
  · rintro rfl; rfl

lemma cj_id : cj φ id = id := by funext z; simp [cj]

@[simp] lemma cj_eq_id {f : ℂ → ℂ} : cj φ f = id ↔ f = id := by
  constructor
  · intro h; exact (cj_inj φ).mp (h.trans (cj_id φ).symm)
  · rintro rfl; exact cj_id φ

lemma isTr_cj_of {f : ℂ → ℂ} : IsTr f → IsTr (cj φ f) := by
  rintro ⟨t, ht⟩
  refine ⟨φ.linear t, fun z => ?_⟩
  obtain ⟨w, rfl⟩ := φ.surjective z
  simp only [cj, AffineEquiv.symm_apply_apply]
  rw [ht, aff_apply φ (w + t), aff_apply φ w, map_add]; ring

lemma isHalf_cj_of {f : ℂ → ℂ} : IsHalf f → IsHalf (cj φ f) := by
  rintro ⟨p, hp⟩
  refine ⟨φ.linear p + 2 * φ 0, fun z => ?_⟩
  obtain ⟨w, rfl⟩ := φ.surjective z
  simp only [cj, AffineEquiv.symm_apply_apply]
  rw [aff_apply φ (f w), aff_apply φ w, ← hp w, map_add]; ring

@[simp] lemma isTr_cj {f : ℂ → ℂ} : IsTr (cj φ f) ↔ IsTr f :=
  ⟨fun h => by have := isTr_cj_of φ.symm h; rwa [cj_symm] at this, isTr_cj_of φ⟩

@[simp] lemma isHalf_cj {f : ℂ → ℂ} : IsHalf (cj φ f) ↔ IsHalf f :=
  ⟨fun h => by have := isHalf_cj_of φ.symm h; rwa [cj_symm] at this, isHalf_cj_of φ⟩

@[simp] lemma op_cj {f : ℂ → ℂ} : Op (cj φ f) ↔ Op f := by
  simp only [Op, cj_comp, isTr_cj, isHalf_cj]

@[simp] lemma mir_cj {f : ℂ → ℂ} : Mir (cj φ f) ↔ Mir f := by
  simp only [Mir, op_cj, cj_comp, cj_eq_id]

end cj

lemma SEquiv.image {S₁ S₂ : Set (ℂ → ℂ)} (h : SEquiv S₁ S₂) :
    ∃ φ : ℂ ≃ᵃ[ℝ] ℂ, S₂ = cj φ '' S₁ := by
  obtain ⟨φ, h1, h2⟩ := h
  have key : ∀ f h : ℂ → ℂ, (∀ z, φ (f z) = h (φ z)) → h = cj φ f := by
    intro f h hfh
    funext w
    simp only [cj]
    rw [hfh, AffineEquiv.apply_symm_apply]
  refine ⟨φ, Set.ext fun h => ⟨fun hh => ?_, ?_⟩⟩
  · obtain ⟨f, hf, hfh⟩ := h2 h hh
    exact ⟨f, hf, (key f h hfh).symm⟩
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨h, hh, hfh⟩ := h1 f hf
    rwa [← key f h hfh]

/-! ### The invariants -/

def R2 (S : Set (ℂ → ℂ)) : Prop := ∃ f ∈ S, IsHalf f
def E3 (S : Set (ℂ → ℂ)) : Prop := ∃ f ∈ S, f ∘ f ∘ f = id ∧ ¬ f = id
def R4 (S : Set (ℂ → ℂ)) : Prop := ∃ f ∈ S, IsHalf (f ∘ f)
def HasOp (S : Set (ℂ → ℂ)) : Prop := ∃ f ∈ S, Op f
def M1 (S : Set (ℂ → ℂ)) : Prop := ∃ f ∈ S, Mir f
def I2 (S : Set (ℂ → ℂ)) : Prop := ∃ f ∈ S, Op f ∧ ∀ t ∈ S, IsTr t → ¬ f ∘ f = t ∘ t
def M2 (S : Set (ℂ → ℂ)) : Prop := ∃ f ∈ S, ∃ g ∈ S, Mir f ∧ Mir g ∧ IsHalf (f ∘ g)
def M4 (S : Set (ℂ → ℂ)) : Prop :=
  ∃ f ∈ S, ∃ g ∈ S, Mir f ∧ Mir g ∧ IsHalf ((f ∘ g) ∘ (f ∘ g))
def J (S : Set (ℂ → ℂ)) : Prop :=
  ∀ f ∈ S, f ∘ f ∘ f = id → ¬ f = id → ∃ m ∈ S, Mir m ∧ (m ∘ f) ∘ (m ∘ f) = id

section inv
variable (φ : ℂ ≃ᵃ[ℝ] ℂ) (S : Set (ℂ → ℂ))

lemma R2_cj : R2 (cj φ '' S) ↔ R2 S := by
  simp only [R2, Set.exists_mem_image, isHalf_cj]
lemma E3_cj : E3 (cj φ '' S) ↔ E3 S := by
  simp only [E3, Set.exists_mem_image, cj_comp, cj_eq_id]
lemma R4_cj : R4 (cj φ '' S) ↔ R4 S := by
  simp only [R4, Set.exists_mem_image, cj_comp, isHalf_cj]
lemma HasOp_cj : HasOp (cj φ '' S) ↔ HasOp S := by
  simp only [HasOp, Set.exists_mem_image, op_cj]
lemma M1_cj : M1 (cj φ '' S) ↔ M1 S := by
  simp only [M1, Set.exists_mem_image, mir_cj]
lemma I2_cj : I2 (cj φ '' S) ↔ I2 S := by
  simp only [I2, Set.exists_mem_image, Set.forall_mem_image, cj_comp, op_cj, isTr_cj, cj_inj]
lemma M2_cj : M2 (cj φ '' S) ↔ M2 S := by
  simp only [M2, Set.exists_mem_image, cj_comp, mir_cj, isHalf_cj]
lemma M4_cj : M4 (cj φ '' S) ↔ M4 S := by
  simp only [M4, Set.exists_mem_image, cj_comp, mir_cj, isHalf_cj]
lemma J_cj : J (cj φ '' S) ↔ J S := by
  simp only [J, Set.exists_mem_image, Set.forall_mem_image, cj_comp, mir_cj, cj_eq_id]

end inv

/-! ### Evaluating the basic predicates on `rot` and `ref` -/

lemma isTr_rot {u b : ℂ} : IsTr (rot u b) ↔ u = 1 := by
  constructor
  · rintro ⟨t, ht⟩
    have h0 := ht 0
    have h1 := ht 1
    simp only [rot_apply, mul_zero, zero_add, mul_one] at h0 h1
    linear_combination h1 - h0
  · rintro rfl; exact ⟨b, fun z => by simp⟩

lemma not_isTr_ref {v c : ℂ} : ¬IsTr (ref v c) := by
  rintro ⟨t, ht⟩
  have h0 := ht 0
  have h1 := ht 1
  have hI := ht I
  simp only [ref_apply, map_zero, mul_zero, zero_add, map_one, mul_one, conj_I] at h0 h1 hI
  have hv : v = 1 := by linear_combination h1 - h0
  have : (2 : ℂ) * I = 0 := by linear_combination h0 - hI - I * hv
  simp at this

lemma isHalf_rot {u b : ℂ} : IsHalf (rot u b) ↔ u = -1 := by
  constructor
  · rintro ⟨p, hp⟩
    have h0 := hp 0
    have h1 := hp 1
    simp only [rot_apply, mul_zero, zero_add, mul_one, add_zero] at h0 h1
    linear_combination h1 - h0
  · rintro rfl; exact ⟨b, fun z => by simp⟩

lemma not_isHalf_ref {v c : ℂ} : ¬IsHalf (ref v c) := by
  rintro ⟨p, hp⟩
  have h0 := hp 0
  have h1 := hp 1
  have hI := hp I
  simp only [ref_apply, map_zero, mul_zero, zero_add, map_one, mul_one, conj_I, add_zero]
    at h0 h1 hI
  have hv : v = -1 := by linear_combination h1 - h0
  have : (2 : ℂ) * I = 0 := by linear_combination hI - h0 + I * hv
  simp at this

lemma op_ref {v c : ℂ} (hv : ‖v‖ = 1) : Op (ref v c) := by
  refine ⟨not_isTr_ref, ?_, not_isHalf_ref⟩
  rw [ref_comp_ref, mul_conj_of_norm_one hv]
  exact isTr_rot.mpr rfl

lemma not_op_rot {u b : ℂ} : ¬Op (rot u b) := by
  rintro ⟨h1, h2, h3⟩
  rw [rot_comp_rot, isTr_rot] at h2
  have : (u - 1) * (u + 1) = 0 := by linear_combination h2
  rcases mul_eq_zero.mp this with h | h
  · exact h1 (isTr_rot.mpr (by linear_combination h))
  · exact h3 (isHalf_rot.mpr (by linear_combination h))

lemma ref_sq {v c : ℂ} (hv : ‖v‖ = 1) : ref v c ∘ ref v c = id ↔ v * conj c + c = 0 := by
  rw [ref_comp_ref, mul_conj_of_norm_one hv]
  constructor
  · intro h; rw [← rot_one_zero] at h; exact (rot_inj h).2
  · intro h; rw [h, rot_one_zero]

lemma mir_ref {v c : ℂ} (hv : ‖v‖ = 1) : Mir (ref v c) ↔ v * conj c + c = 0 := by
  rw [Mir, ref_sq hv]
  exact ⟨fun h => h.2, fun h => ⟨op_ref hv, h⟩⟩

variable {S : Set (ℂ → ℂ)}

lemma IsPGroup.op_cases (hS : IsPGroup S) {f : ℂ → ℂ} (hf : f ∈ S) (hm : Op f) :
    ∃ v c, f = ref v c ∧ ‖v‖ = 1 := by
  obtain ⟨u, b, hu, rfl | rfl⟩ := hS.form f hf
  · exact absurd hm not_op_rot
  · exact ⟨u, b, rfl, hu⟩

lemma IsPGroup.mir_cases (hS : IsPGroup S) {f : ℂ → ℂ} (hf : f ∈ S) (hm : Mir f) :
    ∃ v c, f = ref v c ∧ ‖v‖ = 1 ∧ v * conj c + c = 0 := by
  obtain ⟨v, c, rfl, hv⟩ := hS.op_cases hf hm.1
  exact ⟨v, c, rfl, hv, (mir_ref hv).mp hm⟩

lemma R2_iff (hS : IsPGroup S) : R2 S ↔ ∃ b, rot (-1) b ∈ S := by
  constructor
  · rintro ⟨f, hf, hh⟩
    obtain ⟨u, b, hu, rfl | rfl⟩ := hS.form f hf
    · obtain rfl := isHalf_rot.mp hh
      exact ⟨b, hf⟩
    · exact absurd hh not_isHalf_ref
  · rintro ⟨b, hb⟩; exact ⟨_, hb, isHalf_rot.mpr rfl⟩

lemma rot_cube (u b : ℂ) :
    rot u b ∘ rot u b ∘ rot u b = rot (u * (u * u)) (u * (u * b + b) + b) := by
  rw [rot_comp_rot, rot_comp_rot]

lemma rot_cube_id {u b : ℂ} (h3 : u ^ 3 = 1) (hne : u ≠ 1) :
    rot u b ∘ rot u b ∘ rot u b = id := by
  have h : u ^ 2 + u + 1 = 0 := by
    have : (u - 1) * (u ^ 2 + u + 1) = 0 := by linear_combination h3
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
  rw [rot_cube, ← rot_one_zero]
  exact rot_congr (by linear_combination h3) (by linear_combination b * h)

lemma cube_cases (hS : IsPGroup S) {f : ℂ → ℂ} (hf : f ∈ S) (h3 : f ∘ f ∘ f = id)
    (hne : ¬ f = id) : ∃ u b, f = rot u b ∧ u ^ 3 = 1 ∧ u ≠ 1 := by
  obtain ⟨u, b, hu, rfl | rfl⟩ := hS.form f hf
  · rw [rot_cube, ← rot_one_zero] at h3
    obtain ⟨e1, e2⟩ := rot_inj h3
    refine ⟨u, b, rfl, by linear_combination e1, ?_⟩
    rintro rfl
    apply hne
    have hb : b = 0 := by
      have : (3 : ℂ) * b = 0 := by linear_combination e2
      simpa using this
    rw [hb, rot_one_zero]
  · exfalso
    rw [ref_comp_ref, ref_comp_rot, ← rot_one_zero] at h3
    have := (rot_eq_ref h3.symm).1
    simp at this

lemma E3_iff (hS : IsPGroup S) : E3 S ↔ ∃ u b, rot u b ∈ S ∧ u ^ 3 = 1 ∧ u ≠ 1 := by
  constructor
  · rintro ⟨f, hf, h3, hne⟩
    obtain ⟨u, b, rfl, h⟩ := cube_cases hS hf h3 hne
    exact ⟨u, b, hf, h⟩
  · rintro ⟨u, b, h, h3, hne⟩
    refine ⟨_, h, rot_cube_id h3 hne, ?_⟩
    rw [← rot_one_zero]
    exact fun e => hne (rot_inj e).1

lemma R4_iff (hS : IsPGroup S) : R4 S ↔ ∃ u b, rot u b ∈ S ∧ u * u = -1 := by
  constructor
  · rintro ⟨f, hf, hh⟩
    obtain ⟨u, b, hu, rfl | rfl⟩ := hS.form f hf
    · rw [rot_comp_rot] at hh
      exact ⟨u, b, hf, isHalf_rot.mp hh⟩
    · rw [ref_comp_ref] at hh
      have := isHalf_rot.mp hh
      rw [mul_conj_of_norm_one hu] at this
      norm_num at this
  · rintro ⟨u, b, h, e⟩
    refine ⟨_, h, ?_⟩
    rw [rot_comp_rot]; exact isHalf_rot.mpr e

lemma HasOp_iff (hS : IsPGroup S) : HasOp S ↔ ∃ v c, ref v c ∈ S := by
  constructor
  · rintro ⟨f, hf, hh⟩
    obtain ⟨v, c, rfl, -⟩ := hS.op_cases hf hh
    exact ⟨v, c, hf⟩
  · rintro ⟨v, c, h⟩; exact ⟨_, h, op_ref (hS.norm_of_ref h)⟩

lemma M1_iff (hS : IsPGroup S) : M1 S ↔ ∃ v c, ref v c ∈ S ∧ v * conj c + c = 0 := by
  constructor
  · rintro ⟨f, hf, hm⟩
    obtain ⟨v, c, rfl, -, e⟩ := hS.mir_cases hf hm
    exact ⟨v, c, hf, e⟩
  · rintro ⟨v, c, h, e⟩
    exact ⟨_, h, (mir_ref (hS.norm_of_ref h)).mpr e⟩

lemma I2_iff (hS : IsPGroup S) :
    I2 S ↔ ∃ v c, ref v c ∈ S ∧ ∀ t, rot 1 t ∈ S → v * conj c + c ≠ t + t := by
  constructor
  · rintro ⟨f, hf, hop, h⟩
    obtain ⟨v, c, rfl, hv⟩ := hS.op_cases hf hop
    refine ⟨v, c, hf, fun t ht e => h _ ht (isTr_rot.mpr rfl) ?_⟩
    rw [ref_comp_ref, rot_comp_rot, mul_conj_of_norm_one hv]
    exact rot_congr (by ring) (by rw [e]; ring)
  · rintro ⟨v, c, hf, h⟩
    have hv := hS.norm_of_ref hf
    refine ⟨_, hf, op_ref hv, fun t ht htr e => ?_⟩
    obtain ⟨u, b, hu, rfl | rfl⟩ := hS.form t ht
    · obtain rfl := isTr_rot.mp htr
      rw [ref_comp_ref, rot_comp_rot] at e
      exact h b ht (by rw [(rot_inj e).2]; ring)
    · exact not_isTr_ref htr

lemma M2_iff (hS : IsPGroup S) :
    M2 S ↔ ∃ v c v' c', ref v c ∈ S ∧ ref v' c' ∈ S ∧ v * conj c + c = 0 ∧
      v' * conj c' + c' = 0 ∧ v * conj v' = -1 := by
  constructor
  · rintro ⟨f, hf, g, hg, hmf, hmg, hh⟩
    obtain ⟨v, c, rfl, -, e⟩ := hS.mir_cases hf hmf
    obtain ⟨v', c', rfl, -, e'⟩ := hS.mir_cases hg hmg
    rw [ref_comp_ref] at hh
    exact ⟨v, c, v', c', hf, hg, e, e', isHalf_rot.mp hh⟩
  · rintro ⟨v, c, v', c', hf, hg, e, e', h⟩
    refine ⟨_, hf, _, hg, (mir_ref (hS.norm_of_ref hf)).mpr e,
      (mir_ref (hS.norm_of_ref hg)).mpr e', ?_⟩
    rw [ref_comp_ref]; exact isHalf_rot.mpr h

lemma M4_iff (hS : IsPGroup S) :
    M4 S ↔ ∃ v c v' c', ref v c ∈ S ∧ ref v' c' ∈ S ∧ v * conj c + c = 0 ∧
      v' * conj c' + c' = 0 ∧ (v * conj v') * (v * conj v') = -1 := by
  constructor
  · rintro ⟨f, hf, g, hg, hmf, hmg, hh⟩
    obtain ⟨v, c, rfl, -, e⟩ := hS.mir_cases hf hmf
    obtain ⟨v', c', rfl, -, e'⟩ := hS.mir_cases hg hmg
    rw [ref_comp_ref, rot_comp_rot] at hh
    exact ⟨v, c, v', c', hf, hg, e, e', isHalf_rot.mp hh⟩
  · rintro ⟨v, c, v', c', hf, hg, e, e', h⟩
    refine ⟨_, hf, _, hg, (mir_ref (hS.norm_of_ref hf)).mpr e,
      (mir_ref (hS.norm_of_ref hg)).mpr e', ?_⟩
    rw [ref_comp_ref, rot_comp_rot]; exact isHalf_rot.mpr h

lemma J_iff (hS : IsPGroup S) :
    J S ↔ ∀ u b, rot u b ∈ S → u ^ 3 = 1 → u ≠ 1 → ∃ v c, ref v c ∈ S ∧ v * conj c + c = 0 ∧
      (v * conj u) * conj (v * conj b + c) + (v * conj b + c) = 0 := by
  constructor
  · intro h u b hf h3 hne
    have hne' : ¬ rot u b = id := by
      rw [← rot_one_zero]; exact fun e => hne (rot_inj e).1
    obtain ⟨m, hm, hmir, e2⟩ := h _ hf (rot_cube_id h3 hne) hne'
    obtain ⟨v, c, rfl, hv, e⟩ := hS.mir_cases hm hmir
    refine ⟨v, c, hm, e, ?_⟩
    rw [ref_comp_rot] at e2
    have hn : ‖v * conj u‖ = 1 := by
      rw [norm_mul, hv, Complex.norm_conj, hS.norm_of_rot hf, one_mul]
    exact (ref_sq hn).mp e2
  · intro h f hf h3 hne
    obtain ⟨u, b, rfl, hu3, hu1⟩ := cube_cases hS hf h3 hne
    obtain ⟨v, c, hm, e, e2⟩ := h u b hf hu3 hu1
    have hv := hS.norm_of_ref hm
    refine ⟨_, hm, (mir_ref hv).mpr e, ?_⟩
    rw [ref_comp_rot]
    have hn : ‖v * conj u‖ = 1 := by
      rw [norm_mul, hv, Complex.norm_conj, hS.norm_of_rot hf, one_mul]
    exact (ref_sq hn).mpr e2

end

end Submission.Plane
