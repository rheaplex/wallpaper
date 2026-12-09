import Submission.Structure

/-!
# The rotation subgroup of a plane group

Crystallographic restriction (rotation orders `1, 2, 3, 4, 6`) and the resulting
structural description `RotStr` of the orientation-preserving part.
-/

namespace Submission.Plane

open Complex ComplexConjugate Submission.Lattice

noncomputable section

/-- `u` is the linear part of some orientation-preserving element of `S`. -/
def HasRot (S : Set (ℂ → ℂ)) (u : ℂ) : Prop := ∃ b, rot u b ∈ S

lemma sqrt3_ne_int (k : ℤ) : (k : ℝ) ≠ Real.sqrt 3 := by
  intro h
  have h2 : (k : ℝ) * k = 3 := by rw [h]; exact sqrt3_sq
  have h3 : k * k = 3 := by exact_mod_cast h2
  have h4 : k ≤ 2 := by nlinarith
  have h5 : -2 ≤ k := by nlinarith
  interval_cases k <;> omega

lemma ω_cube : ω ^ 3 = -1 := by linear_combination (ω + 1) * ω_sq
lemma ω_six : ω ^ 6 = 1 := by linear_combination (ω ^ 3 - 1) * ω_cube
lemma ωm1_cube : (ω - 1) ^ 3 = 1 := by rw [← ω_sq, ← pow_mul]; exact ω_six
lemma ωm1_six : (ω - 1) ^ 6 = 1 := by
  rw [show 6 = 3 * 2 from rfl, pow_mul, ωm1_cube, one_pow]
lemma negω_cube : (-ω) ^ 3 = 1 := by rw [neg_pow, ω_cube]; norm_num
lemma negω_six : (-ω) ^ 6 = 1 := by
  rw [show 6 = 3 * 2 from rfl, pow_mul, negω_cube, one_pow]
lemma omω_six : (1 - ω) ^ 6 = 1 := by
  rw [show (1 - ω) = -(ω - 1) by ring, neg_pow, ωm1_six]; norm_num
lemma I_four : (I : ℂ) ^ 4 = 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, I_sq]; norm_num
lemma negI_four : (-I : ℂ) ^ 4 = 1 := by rw [neg_pow, I_four]; norm_num
lemma ωm1_sq : (ω - 1) ^ 2 = -ω := by linear_combination ω_sq
lemma ω_ne_one : ω ≠ 1 := by
  intro h; have := congrArg Complex.im h; rw [one_im] at this; exact ω_im_ne this
lemma ωm1_ne_one : ω - 1 ≠ 1 := by
  intro h; have := congrArg Complex.im h
  simp only [sub_im, one_im, sub_zero] at this; exact ω_im_ne this
lemma I_ne_one : (I : ℂ) ≠ 1 := by
  intro h; have := congrArg Complex.im h; simp at this
lemma neg_one_ne_one : (-1 : ℂ) ≠ 1 := by norm_num

namespace IsPGroup

variable {S : Set (ℂ → ℂ)} (hS : IsPGroup S)
include hS

lemma hasRot_one : HasRot S 1 := ⟨0, hS.one⟩

lemma hasRot_mul {u u' : ℂ} (h : HasRot S u) (h' : HasRot S u') : HasRot S (u * u') := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨b', hb'⟩ := h'
  have := hS.mul _ hb _ hb'
  rw [rot_comp_rot] at this
  exact ⟨_, this⟩

lemma hasRot_conj {u : ℂ} (h : HasRot S u) : HasRot S (conj u) := by
  obtain ⟨b, hb⟩ := h
  exact ⟨_, hS.rot_inv hb⟩

lemma hasRot_T {u t : ℂ} (h : HasRot S u) (ht : t ∈ hS.T) : u * t ∈ hS.T := by
  obtain ⟨b, hb⟩ := h
  exact hS.rot_smul_T hb ht

lemma T_disc : Discrete hS.T := hS.T_discrete
lemma T_rank2 : Rank2 hS.T := hS.T_rank

lemma exists_shortest :
    ∃ a ∈ hS.T, a ≠ 0 ∧ ∀ t ∈ hS.T, t ≠ 0 → ‖a‖ ≤ ‖t‖ := by
  obtain ⟨t1, t2, h1, -, h12⟩ := hS.T_rank
  have t1ne : t1 ≠ 0 := by rintro rfl; simp at h12
  exact exists_min hS.T_disc (fun t => t ≠ 0) h1 t1ne

/-- Crystallographic restriction: the trace of a rotation in `S` is an integer. -/
lemma two_re_int {u : ℂ} (h : HasRot S u) : ∃ k : ℤ, 2 * u.re = k := by
  obtain ⟨a, haT, ha0, hmin⟩ := hS.exists_shortest
  have h1 := hS.hasRot_T h haT
  have h2 := hS.hasRot_T (hS.hasRot_conj h) haT
  have h3 := hS.T.add_mem h1 h2
  have e : u * a + conj u * a = ((2 * u.re : ℝ) : ℂ) * a := by
    rw [← add_mul, Complex.add_conj]
  rw [e] at h3
  have hpar : (conj a * (((2 * u.re : ℝ) : ℂ) * a)).im = 0 := by
    have : conj a * (((2 * u.re : ℝ) : ℂ) * a) = ((2 * u.re * normSq a : ℝ) : ℂ) := by
      push_cast; rw [← Complex.mul_conj]; ring
    rw [this]; exact Complex.ofReal_im _
  obtain ⟨k, hk⟩ := int_mul_of_shortest haT ha0 hmin h3 hpar
  refine ⟨k, ?_⟩
  have := mul_right_cancel₀ ha0 hk
  exact_mod_cast this

lemma hasRot_eight {u : ℂ} (h : HasRot S u) :
    u = 1 ∨ u = -1 ∨ u = I ∨ u = -I ∨ u = ω ∨ u = 1 - ω ∨ u = ω - 1 ∨ u = -ω := by
  obtain ⟨k, hk⟩ := hS.two_re_int h
  obtain ⟨b, hb⟩ := h
  have hn := hS.norm_of_rot hb
  have hsq : u.re * u.re + u.im * u.im = 1 := by
    have := Complex.normSq_eq_norm_sq u
    rw [hn, Complex.normSq_apply] at this
    linarith
  have hk2 : (k : ℝ) * k ≤ 4 := by rw [← hk]; nlinarith [mul_self_nonneg u.im]
  have hk2' : k * k ≤ 4 := by exact_mod_cast hk2
  have hk3 : k ≤ 2 := by nlinarith
  have hk4 : -2 ≤ k := by nlinarith
  have hs := sqrt3_sq
  interval_cases k
  · -- k = -2
    have hre : u.re = -1 := by push_cast at hk; linarith
    have him : u.im = 0 := by
      have : u.im * u.im = 0 := by rw [hre] at hsq; linarith
      simpa using this
    right; left; exact Complex.ext (by simp [hre]) (by simp [him])
  · -- k = -1
    have hre : u.re = -1 / 2 := by push_cast at hk; linarith
    have him : (u.im - Real.sqrt 3 / 2) * (u.im + Real.sqrt 3 / 2) = 0 := by
      rw [hre] at hsq; nlinarith
    rcases mul_eq_zero.mp him with h' | h'
    · right; right; right; right; right; right; left
      exact Complex.ext (by simp [hre, ω_re]; norm_num) (by simp [ω_im]; linarith)
    · right; right; right; right; right; right; right
      exact Complex.ext (by simp [hre, ω_re]; norm_num) (by simp [ω_im]; linarith)
  · -- k = 0
    have hre : u.re = 0 := by push_cast at hk; linarith
    have him : (u.im - 1) * (u.im + 1) = 0 := by rw [hre] at hsq; nlinarith
    rcases mul_eq_zero.mp him with h' | h'
    · right; right; left; exact Complex.ext (by simp [hre]) (by simp; linarith)
    · right; right; right; left; exact Complex.ext (by simp [hre]) (by simp; linarith)
  · -- k = 1
    have hre : u.re = 1 / 2 := by push_cast at hk; linarith
    have him : (u.im - Real.sqrt 3 / 2) * (u.im + Real.sqrt 3 / 2) = 0 := by
      rw [hre] at hsq; nlinarith
    rcases mul_eq_zero.mp him with h' | h'
    · right; right; right; right; left
      exact Complex.ext (by simp [hre, ω_re]) (by simp [ω_im]; linarith)
    · right; right; right; right; right; left
      exact Complex.ext (by simp [hre, ω_re]; norm_num) (by simp [ω_im]; linarith)
  · -- k = 2
    have hre : u.re = 1 := by push_cast at hk; linarith
    have him : u.im = 0 := by
      have : u.im * u.im = 0 := by rw [hre] at hsq; linarith
      simpa using this
    left; exact Complex.ext (by simp [hre]) (by simp [him])

lemma no_I_hex (hI : HasRot S I) {u : ℂ} (h : HasRot S u)
    (hu : u = ω ∨ u = 1 - ω ∨ u = ω - 1 ∨ u = -ω) : False := by
  obtain ⟨k, hk⟩ := hS.two_re_int (hS.hasRot_mul hI h)
  have e : (I * u).re = -u.im := by simp
  rw [e] at hk
  rcases hu with rfl | rfl | rfl | rfl
  · rw [ω_im] at hk
    exact sqrt3_ne_int (-k) (by push_cast; linarith)
  · simp only [sub_im, one_im, zero_sub, ω_im] at hk
    exact sqrt3_ne_int k (by linarith)
  · simp only [sub_im, one_im, sub_zero, ω_im] at hk
    exact sqrt3_ne_int (-k) (by push_cast; linarith)
  · simp only [neg_im, ω_im] at hk
    exact sqrt3_ne_int k (by linarith)

lemma pow_center {g b0 : ℂ} (hg : rot g b0 ∈ S) (hg1 : g ≠ 1) :
    ∀ k : ℕ, rot (g ^ k) ((1 - g ^ k) * (b0 / (1 - g))) ∈ S := by
  have hne : (1 : ℂ) - g ≠ 0 := sub_ne_zero.mpr (Ne.symm hg1)
  intro k
  induction k with
  | zero => simpa using hS.one
  | succ k ih =>
    have := hS.mul _ hg _ ih
    rw [rot_comp_rot] at this
    have e1 : g * g ^ k = g ^ (k + 1) := by ring
    have e2 : g * ((1 - g ^ k) * (b0 / (1 - g))) + b0 = (1 - g ^ (k + 1)) * (b0 / (1 - g)) := by
      field_simp; ring
    rwa [e1, e2] at this

lemma mem_of_centers {n : ℕ} {z0 : ℂ} (hU : ∀ u, HasRot S u ↔ u ^ n = 1)
    (hz : ∀ u : ℂ, u ^ n = 1 → rot u ((1 - u) * z0) ∈ S) (u b : ℂ) :
    rot u b ∈ S ↔ u ^ n = 1 ∧ b - (1 - u) * z0 ∈ hS.T := by
  constructor
  · intro h
    have hu := (hU u).mp ⟨b, h⟩
    exact ⟨hu, hS.rot_sub_mem (hz u hu) h⟩
  · rintro ⟨hu, ht⟩
    have := hS.rot_add (hz u hu) ht
    simpa using this

/-- Classification of the rotation part: order and common centre. -/
theorem rot_cases :
    (HasRot S I ∧ ∃ z0, ∀ u b, rot u b ∈ S ↔ u ^ 4 = 1 ∧ b - (1 - u) * z0 ∈ hS.T) ∨
    (¬HasRot S I ∧ HasRot S ω ∧
      ∃ z0, ∀ u b, rot u b ∈ S ↔ u ^ 6 = 1 ∧ b - (1 - u) * z0 ∈ hS.T) ∨
    (¬HasRot S I ∧ ¬HasRot S ω ∧ HasRot S (ω - 1) ∧
      ∃ z0, ∀ u b, rot u b ∈ S ↔ u ^ 3 = 1 ∧ b - (1 - u) * z0 ∈ hS.T) ∨
    (¬HasRot S I ∧ ¬HasRot S ω ∧ ¬HasRot S (ω - 1) ∧
      ∃ z0, ∀ u b, rot u b ∈ S ↔ u ^ 2 = 1 ∧ b - (1 - u) * z0 ∈ hS.T) ∨
    (¬HasRot S I ∧ ¬HasRot S ω ∧ ¬HasRot S (ω - 1) ∧
      ∃ z0, ∀ u b, rot u b ∈ S ↔ u ^ 1 = 1 ∧ b - (1 - u) * z0 ∈ hS.T) := by
  have hcI : conj I = -I := conj_I
  by_cases hI : HasRot S I
  · -- order 4
    left
    refine ⟨hI, ?_⟩
    have hU : ∀ u, HasRot S u ↔ u ^ 4 = 1 := by
      intro u
      constructor
      · intro h
        rcases hS.hasRot_eight h with rfl | rfl | rfl | rfl | h' | h' | h' | h'
        · simp
        · norm_num
        · exact I_four
        · exact negI_four
        · exact (hS.no_I_hex hI h (Or.inl h')).elim
        · exact (hS.no_I_hex hI h (Or.inr (Or.inl h'))).elim
        · exact (hS.no_I_hex hI h (Or.inr (Or.inr (Or.inl h')))).elim
        · exact (hS.no_I_hex hI h (Or.inr (Or.inr (Or.inr h')))).elim
      · intro h
        rcases pow_four_eq_one h with rfl | rfl | rfl | rfl
        · exact hS.hasRot_one
        · have := hS.hasRot_mul hI hI; rwa [I_mul_I] at this
        · exact hI
        · have := hS.hasRot_conj hI; rwa [hcI] at this
    obtain ⟨b0, hb0⟩ := hI
    have hc := hS.pow_center hb0 I_ne_one
    refine ⟨b0 / (1 - I), hS.mem_of_centers hU ?_⟩
    intro u hu
    rcases pow_four_eq_one hu with rfl | rfl | rfl | rfl
    · simpa using hc 0
    · have := hc 2; rwa [I_sq] at this
    · simpa using hc 1
    · have := hc 3; rwa [I_pow_three] at this
  right
  by_cases hω : HasRot S ω
  · -- order 6
    left
    refine ⟨hI, hω, ?_⟩
    have h2 : HasRot S (ω - 1) := by
      have := hS.hasRot_mul hω hω; rwa [← pow_two, ω_sq] at this
    have h3 : HasRot S (-1) := by
      have := hS.hasRot_mul h2 hω
      rwa [show (ω - 1) * ω = -1 by linear_combination ω_sq] at this
    have h4 : HasRot S (-ω) := by
      have := hS.hasRot_mul h3 hω; rwa [neg_one_mul] at this
    have h5 : HasRot S (1 - ω) := by
      have := hS.hasRot_conj hω; rwa [ω_conj] at this
    have hU : ∀ u, HasRot S u ↔ u ^ 6 = 1 := by
      intro u
      constructor
      · intro h
        rcases hS.hasRot_eight h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · norm_num
        · exact absurd h hI
        · have := hS.hasRot_conj h
          rw [map_neg, hcI, neg_neg] at this; exact absurd this hI
        · exact ω_six
        · exact omω_six
        · exact ωm1_six
        · exact negω_six
      · intro h
        rcases pow_six_eq_one h with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hS.hasRot_one
        · exact h3
        · exact hω
        · exact h5
        · exact h4
        · exact h2
    obtain ⟨b0, hb0⟩ := hω
    have hc := hS.pow_center hb0 ω_ne_one
    refine ⟨b0 / (1 - ω), hS.mem_of_centers hU ?_⟩
    intro u hu
    rcases pow_six_eq_one hu with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using hc 0
    · have := hc 3; rwa [ω_cube] at this
    · simpa using hc 1
    · have := hc 5
      rwa [show ω ^ 5 = 1 - ω by linear_combination (ω ^ 3 + ω ^ 2 - 1) * ω_sq] at this
    · have := hc 4
      rwa [show ω ^ 4 = -ω by linear_combination (ω ^ 2 + ω) * ω_sq] at this
    · have := hc 2; rwa [ω_sq] at this
  right
  have hnoω' : ¬HasRot S (1 - ω) := by
    intro h
    have := hS.hasRot_conj h
    rw [map_sub, map_one, ω_conj] at this
    exact hω (by simpa using this)
  by_cases h2 : HasRot S (ω - 1)
  · -- order 3
    left
    refine ⟨hI, hω, h2, ?_⟩
    have h4 : HasRot S (-ω) := by
      have := hS.hasRot_conj h2
      rwa [map_sub, map_one, ω_conj, show (1 : ℂ) - ω - 1 = -ω by ring] at this
    have hU : ∀ u, HasRot S u ↔ u ^ 3 = 1 := by
      intro u
      constructor
      · intro h
        rcases hS.hasRot_eight h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · have := hS.hasRot_mul h h2
          rw [neg_one_mul, neg_sub] at this; exact absurd this hnoω'
        · exact absurd h hI
        · have := hS.hasRot_conj h
          rw [map_neg, hcI, neg_neg] at this; exact absurd this hI
        · exact absurd h hω
        · exact absurd h hnoω'
        · exact ωm1_cube
        · exact negω_cube
      · intro h
        rcases pow_three_eq_one h with rfl | rfl | rfl
        · exact hS.hasRot_one
        · exact h4
        · exact h2
    obtain ⟨b0, hb0⟩ := h2
    have hc := hS.pow_center hb0 ωm1_ne_one
    refine ⟨b0 / (1 - (ω - 1)), hS.mem_of_centers hU ?_⟩
    intro u hu
    rcases pow_three_eq_one hu with rfl | rfl | rfl
    · simpa using hc 0
    · have := hc 2; rwa [ωm1_sq] at this
    · simpa using hc 1
  right
  have hnoω'' : ¬HasRot S (-ω) := by
    intro h
    have := hS.hasRot_conj h
    rw [map_neg, ω_conj, neg_sub] at this
    exact h2 this
  by_cases hm : HasRot S (-1)
  · -- order 2
    left
    refine ⟨hI, hω, h2, ?_⟩
    have hU : ∀ u, HasRot S u ↔ u ^ 2 = 1 := by
      intro u
      constructor
      · intro h
        rcases hS.hasRot_eight h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · norm_num
        · exact absurd h hI
        · have := hS.hasRot_conj h
          rw [map_neg, hcI, neg_neg] at this; exact absurd this hI
        · exact absurd h hω
        · exact absurd h hnoω'
        · exact absurd h h2
        · exact absurd h hnoω''
      · intro h
        rcases pow_two_eq_one h with rfl | rfl
        · exact hS.hasRot_one
        · exact hm
    obtain ⟨b0, hb0⟩ := hm
    have hc := hS.pow_center hb0 neg_one_ne_one
    refine ⟨b0 / (1 - (-1)), hS.mem_of_centers hU ?_⟩
    intro u hu
    rcases pow_two_eq_one hu with rfl | rfl
    · simpa using hc 0
    · simpa using hc 1
  · -- order 1
    right
    refine ⟨hI, hω, h2, ?_⟩
    have hU : ∀ u, HasRot S u ↔ u ^ 1 = 1 := by
      intro u
      constructor
      · intro h
        rcases hS.hasRot_eight h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · exact absurd h hm
        · exact absurd h hI
        · have := hS.hasRot_conj h
          rw [map_neg, hcI, neg_neg] at this; exact absurd this hI
        · exact absurd h hω
        · exact absurd h hnoω'
        · exact absurd h h2
        · exact absurd h hnoω''
      · intro h
        rw [pow_one] at h; rw [h]; exact hS.hasRot_one
    refine ⟨0, hS.mem_of_centers hU ?_⟩
    intro u hu
    rw [pow_one] at hu; rw [hu]
    simpa using hS.one

end IsPGroup

end

end Submission.Plane
