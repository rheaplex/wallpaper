import Submission.Models

/-!
# Structure of the rotation part of a plane group

A plane group is conjugated onto a model by a real-affine map `w ↦ lam p q w + z₀`, where
`(p, q)` is a suitable basis of the translation lattice and `z₀` a rotation centre.
-/

namespace Submission.Plane

open Complex ComplexConjugate Submission.Lattice

noncomputable section

/-- The real-linear map sending `1 ↦ p`, `I ↦ q`. -/
def lam (p q w : ℂ) : ℂ := (w.re : ℂ) * p + (w.im : ℂ) * q

lemma lam_add (p q w w' : ℂ) : lam p q (w + w') = lam p q w + lam p q w' := by
  simp only [lam, add_re, add_im, ofReal_add]; ring

lemma lam_neg (p q w : ℂ) : lam p q (-w) = -lam p q w := by
  simp only [lam, neg_re, neg_im, ofReal_neg]; ring

lemma lam_sub (p q w w' : ℂ) : lam p q (w - w') = lam p q w - lam p q w' := by
  simp only [lam, sub_re, sub_im, ofReal_sub]; ring

lemma lam_zero (p q : ℂ) : lam p q 0 = 0 := by simp [lam]

lemma lam_int (p q : ℂ) (m n : ℤ) : lam p q (m + n * I) = m * p + n * q := by
  simp [lam]

lemma lam_mul (a w : ℂ) : lam a (I * a) w = w * a := by
  conv_rhs => rw [← Complex.re_add_im w]
  simp only [lam]; ring

lemma lam_eq_zero {p q w : ℂ} (h : (conj p * q).im ≠ 0) (hw : lam p q w = 0) : w = 0 := by
  have h1 : conj p * lam p q w = ((w.re * normSq p : ℝ) : ℂ) + (w.im : ℂ) * (conj p * q) := by
    simp only [lam]; push_cast; rw [← Complex.mul_conj]; ring
  rw [hw, mul_zero] at h1
  have h2 := congrArg Complex.im h1
  simp only [zero_im, add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add] at h2
  have him : w.im = 0 := by
    rcases mul_eq_zero.mp h2.symm with h' | h'
    · exact h'
    · exact absurd h' h
  have hp : p ≠ 0 := by rintro rfl; simp at h
  have h3 : (w.re : ℂ) * p = 0 := by
    have := hw; simp only [lam, him, ofReal_zero, zero_mul, add_zero] at this; exact this
  have hre : w.re = 0 := by
    rcases mul_eq_zero.mp h3 with h' | h'
    · exact_mod_cast h'
    · exact absurd h' hp
  exact Complex.ext hre him

lemma lam_inj {p q w w' : ℂ} (h : (conj p * q).im ≠ 0) (hw : lam p q w = lam p q w') :
    w = w' := by
  have : lam p q (w - w') = 0 := by rw [lam_sub, hw, sub_self]
  exact sub_eq_zero.mp (lam_eq_zero h this)

/-- `lam` as a linear map. -/
def lamL (p q : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun := lam p q
  map_add' := lam_add p q
  map_smul' := by
    intro r w
    simp only [lam, Complex.real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      mul_im, add_zero, RingHom.id_apply, ofReal_mul]
    ring

lemma lamL_injective {p q : ℂ} (h : (conj p * q).im ≠ 0) : Function.Injective (lamL p q) :=
  fun _ _ hw => lam_inj h hw

/-- The affine bijection `w ↦ lam p q w + z₀`. -/
def bAff (p q z0 : ℂ) (h : (conj p * q).im ≠ 0) : ℂ ≃ᵃ[ℝ] ℂ :=
  (LinearEquiv.ofInjectiveEndo (lamL p q) (lamL_injective h)).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ ℂ z0)

@[simp] lemma bAff_apply (p q z0 : ℂ) (h : (conj p * q).im ≠ 0) (w : ℂ) :
    bAff p q z0 h w = lam p q w + z0 := by
  simp [bAff, lamL, add_comm]

lemma lam_surj {p q : ℂ} (h : (conj p * q).im ≠ 0) (t : ℂ) : ∃ w, lam p q w = t := by
  obtain ⟨w, hw⟩ := (bAff p q 0 h).surjective t
  exact ⟨w, by simpa using hw⟩

lemma ind_mul {a : ℂ} (ha : a ≠ 0) : (conj a * (I * a)).im ≠ 0 := by
  have : conj a * (I * a) = I * (normSq a : ℂ) := by rw [← Complex.mul_conj]; ring
  rw [this]
  simpa [normSq_eq_zero] using ha

/-- Structural description of the rotation part of a plane group `S`. -/
structure RotStr {S : Set (ℂ → ℂ)} (hS : IsPGroup S) (n : ℕ) (L : AddSubgroup ℂ)
    (p q z0 : ℂ) : Prop where
  ind : (conj p * q).im ≠ 0
  lin : ∀ u : ℂ, u ^ n = 1 → ∀ w, lam p q (u * w) = u * lam p q w
  lat : ∀ b : ℂ, b ∈ L ↔ lam p q b ∈ hS.T
  mem : ∀ u b : ℂ, rot u b ∈ S ↔ u ^ n = 1 ∧ b - (1 - u) * z0 ∈ hS.T

namespace RotStr

variable {S : Set (ℂ → ℂ)} {hS : IsPGroup S} {n : ℕ} {L : AddSubgroup ℂ} {p q z0 : ℂ}
  (h : RotStr hS n L p q z0)
include h

lemma ha_aux {u b : ℂ} (hu : u ^ n = 1) (hb : b ∈ L) :
    ∃ f ∈ S, ∀ z, bAff p q z0 h.ind (rot u b z) = f (bAff p q z0 h.ind z) := by
  refine ⟨rot u (lam p q b + (1 - u) * z0), (h.mem _ _).mpr ⟨hu, ?_⟩, fun z => ?_⟩
  · have := (h.lat b).mp hb
    simpa using this
  · simp only [bAff_apply, rot_apply, lam_add, h.lin u hu]; ring

lemma hb_aux {u b : ℂ} (hub : rot u b ∈ S) :
    ∃ b', u ^ n = 1 ∧ b' ∈ L ∧ ∀ z, bAff p q z0 h.ind (rot u b' z) = rot u b (bAff p q z0 h.ind z) := by
  obtain ⟨hu, ht⟩ := (h.mem u b).mp hub
  obtain ⟨b', hb'⟩ := lam_surj h.ind (b - (1 - u) * z0)
  refine ⟨b', hu, (h.lat b').mpr (by rw [hb']; exact ht), fun z => ?_⟩
  simp only [bAff_apply, rot_apply, lam_add, h.lin u hu, hb']; ring

/-- Without reflections, `S` is conjugate to the rotation model. -/
theorem equiv_rot (hB : Base n L) (hno : ∀ u b, ref u b ∉ S) : SEquiv (rotSet n L) S := by
  refine equiv_of_gen hB.rotSet_isPGroup hS (bAff p q z0 h.ind) ?_ ?_ (Or.inl ⟨?_, hno⟩)
  · intro u b hub
    obtain ⟨hu, hb⟩ := hB.rot_mem.mp hub
    exact h.ha_aux hu hb
  · intro u b hub
    obtain ⟨b', hu, hb', e⟩ := h.hb_aux hub
    exact ⟨rot u b', ⟨u, b', hu, hb', rfl⟩, e⟩
  · intro u b; exact hB.ref_not_mem_rotSet

/-- With a reflection `ref v c ∈ S` whose linear part corresponds to `v'` in model
coordinates, `S` is conjugate to a model with reflection. -/
theorem equiv_ref (hB : Base n L) {v c v' : ℂ} (hσ : ref v c ∈ S) (hv' : ‖v'‖ = 1)
    (hiv : ∀ w, lam p q (v' * conj w) = v * conj (lam p q w)) :
    ∃ c', Valid n L v' c' ∧ SEquiv (rotSet n L ∪ refSet n L v' c') S := by
  have hv := hS.norm_of_ref hσ
  have hvv := mul_conj_of_norm_one hv
  obtain ⟨c', hc'⟩ := lam_surj h.ind (c - z0 + v * conj z0)
  have hV : Valid n L v' c' := by
    refine ⟨hv', fun b hb => ?_, fun u hu => ?_, ?_⟩
    · rw [h.lat, hiv]
      exact hS.ref_smul_T hσ ((h.lat b).mp hb)
    · rw [h.lat]
      have e1 : lam p q ((1 - u) * c') = (1 - u) * (c - z0 + v * conj z0) := by
        rw [sub_mul, one_mul, lam_sub, h.lin u hu, hc']; ring
      rw [e1]
      have hg : rot u ((1 - u) * z0) ∈ S := (h.mem _ _).mpr ⟨hu, by simp [hS.T.zero_mem]⟩
      have hu1 := hS.norm_of_rot hg
      have huu := mul_conj_of_norm_one hu1
      have h1 := hS.mul _ hg _ hσ
      rw [rot_comp_ref] at h1
      have h2 := hS.mul _ h1 _ h1
      rw [ref_comp_ref] at h2
      have h3 := hS.mul _ hσ _ hσ
      rw [ref_comp_ref, hvv] at h3
      have e2 : u * v * conj (u * v) = 1 := by
        simp only [map_mul]; linear_combination (v * conj v) * huu + hvv
      rw [e2] at h2
      have h4 := hS.T.sub_mem (hS.mem_T.mpr h3) (hS.mem_T.mpr h2)
      have e3 : v * conj c + c - (u * v * conj (u * c + (1 - u) * z0) + (u * c + (1 - u) * z0))
          = (1 - u) * (c - z0 + v * conj z0) := by
        simp only [map_add, map_mul, map_sub, map_one]
        linear_combination (-(v * conj c) + v * conj z0) * huu
      rwa [e3] at h4
    · rw [h.lat]
      have e1 : lam p q (v' * conj c' + c') = v * conj c + c := by
        rw [lam_add, hiv, hc']
        simp only [map_add, map_mul, map_sub, conj_conj]
        linear_combination z0 * hvv
      rw [e1]
      have h3 := hS.mul _ hσ _ hσ
      rw [ref_comp_ref, hvv] at h3
      exact h3
  refine ⟨c', hV, ?_⟩
  refine equiv_of_gen (hB.model_isPGroup hV) hS (bAff p q z0 h.ind) ?_ ?_ (Or.inr ?_)
  · intro u b hub
    obtain ⟨hu, hb⟩ := (hB.rot_mem_model hV).mp hub
    exact h.ha_aux hu hb
  · intro u b hub
    obtain ⟨b', hu, hb', e⟩ := h.hb_aux hub
    exact ⟨rot u b', Or.inl ⟨u, b', hu, hb', rfl⟩, e⟩
  · refine ⟨v', c', v, c, Or.inr ⟨1, 0, one_pow n, L.zero_mem, by simp⟩, hσ, fun z => ?_⟩
    simp only [bAff_apply, ref_apply, lam_add, hiv, hc', map_add]
    ring

end RotStr

end

end Submission.Plane
