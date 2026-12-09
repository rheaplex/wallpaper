import Submission.Normalize

/-!
# Upper bound: every plane group is conjugate to one of the seventeen models
-/

namespace Submission.Plane

open Complex ComplexConjugate Submission.Lattice

noncomputable section

variable {S : Set (ℂ → ℂ)}

/-- Rotation structure for rotation order `≤ 2`, relative to any lattice basis. -/
lemma rotStr_of_basis (hS : IsPGroup S) {n : ℕ} (hn : n = 1 ∨ n = 2) {z0 p q : ℂ}
    (hmem : ∀ u b, rot u b ∈ S ↔ u ^ n = 1 ∧ b - (1 - u) * z0 ∈ hS.T)
    (hp : p ∈ hS.T) (hq : q ∈ hS.T) (hind : (conj p * q).im ≠ 0)
    (hspan : ∀ t ∈ hS.T, ∃ m n : ℤ, t = m * p + n * q) : RotStr hS n Lsq p q z0 := by
  refine ⟨hind, fun u hu w => ?_, fun b => ⟨?_, fun hb => ?_⟩, hmem⟩
  · have hu' : u = 1 ∨ u = -1 := by
      rcases hn with rfl | rfl
      · left; simpa using hu
      · exact pow_two_eq_one hu
    rcases hu' with rfl | rfl
    · simp
    · rw [neg_one_mul, neg_one_mul, lam_neg]
  · rintro ⟨m, k, rfl⟩
    rw [lam_int]
    exact hS.T.add_mem (int_mul_mem hp m) (int_mul_mem hq k)
  · obtain ⟨m, k, hmk⟩ := hspan _ hb
    rw [← lam_int] at hmk
    exact ⟨m, k, lam_inj hind hmk⟩

/-- Rotation structure for rotation order `≥ 3`: the lattice is `ℤ[τ] • a`. -/
lemma rotStr_of_cover (hS : IsPGroup S) {n : ℕ} {τ z0 a : ℂ}
    (hmem : ∀ u b, rot u b ∈ S ↔ u ^ n = 1 ∧ b - (1 - u) * z0 ∈ hS.T)
    (haT : a ∈ hS.T) (ha0 : a ≠ 0) (hmin : ∀ t ∈ hS.T, t ≠ 0 → ‖a‖ ≤ ‖t‖)
    (hτ : ∀ t ∈ hS.T, τ * t ∈ hS.T)
    (hc : ∀ w : ℂ, ∃ m n : ℤ, normSq (w - (m + n * τ)) < 1) :
    RotStr hS n (latt τ) a (I * a) z0 := by
  refine ⟨ind_mul ha0, fun u _ w => by rw [lam_mul, lam_mul]; ring,
    fun b => ⟨?_, fun hb => ?_⟩, hmem⟩
  · rintro ⟨m, k, rfl⟩
    rw [lam_mul]
    have : ((m : ℂ) + k * τ) * a = m * a + k * (τ * a) := by ring
    rw [this]
    exact hS.T.add_mem (int_mul_mem haT m) (int_mul_mem (hτ a haT) k)
  · rw [lam_mul] at hb
    obtain ⟨m, k, hmk⟩ := eq_lattice_of_cover haT ha0 hmin (hτ a haT) hc _ hb
    exact ⟨m, k, mul_right_cancel₀ ha0 hmk⟩

lemma classify_mul (hS : IsPGroup S) {n : ℕ} {L : AddSubgroup ℂ} {a z0 : ℂ} (hB : Base n L)
    (ha0 : a ≠ 0) (str : RotStr hS n L a (I * a) z0) (w0 : WG) (h0 : std w0 = rotSet n L)
    (hnorm : ∀ v c, Valid n L v c →
      ∃ w : WG, SEquiv (rotSet n L ∪ refSet n L v c) (std w)) :
    ∃ w : WG, SEquiv S (std w) := by
  by_cases href : ∃ v c, ref v c ∈ S
  · obtain ⟨v, c, hσ⟩ := href
    have hv := hS.norm_of_ref hσ
    have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha0
    have hv' : ‖v * conj a / a‖ = 1 := by
      rw [norm_div, norm_mul, hv, one_mul, Complex.norm_conj, div_self hna]
    have hiv : ∀ w, lam a (I * a) (v * conj a / a * conj w) = v * conj (lam a (I * a) w) := by
      intro w
      rw [lam_mul, lam_mul, map_mul]
      field_simp
    obtain ⟨c', hV, hE⟩ := str.equiv_ref hB hσ hv' hiv
    obtain ⟨w, hw⟩ := hnorm _ _ hV
    exact ⟨w, hE.symm.trans hw⟩
  · have hno : ∀ u b, ref u b ∉ S := fun u b h => href ⟨u, b, h⟩
    have hE := str.equiv_rot hB hno
    rw [← h0] at hE
    exact ⟨w0, hE.symm⟩

lemma classify_small (hS : IsPGroup S) {n : ℕ} (hn : n = 1 ∨ n = 2) {z0 : ℂ}
    (hmem : ∀ u b, rot u b ∈ S ↔ u ^ n = 1 ∧ b - (1 - u) * z0 ∈ hS.T)
    (hB : Base n Lsq) (w0 : WG) (h0 : std w0 = rotSet n Lsq)
    (hnorm1 : ∀ c, Valid n Lsq 1 c →
      ∃ w : WG, SEquiv (rotSet n Lsq ∪ refSet n Lsq 1 c) (std w))
    (hnormI : ∀ c, Valid n Lsq I c →
      ∃ w : WG, SEquiv (rotSet n Lsq ∪ refSet n Lsq I c) (std w)) :
    ∃ w : WG, SEquiv S (std w) := by
  by_cases href : ∃ v c, ref v c ∈ S
  · obtain ⟨v, c, hσ⟩ := href
    have hv := hS.norm_of_ref hσ
    have hvv := mul_conj_of_norm_one hv
    obtain ⟨p, q, hp, hq, hind, hspan, hpq⟩ :=
      exists_refl_basis hS.T_disc hS.T_rank2 hv (fun t ht => hS.ref_smul_T hσ ht)
    have str := rotStr_of_basis hS hn hmem hp hq hind hspan
    rcases hpq with ⟨hp', hq'⟩ | hp'
    · have hiv : ∀ w, lam p q (1 * conj w) = v * conj (lam p q w) := by
        intro w
        simp only [lam, one_mul, conj_re, conj_im, map_add, map_mul, Complex.conj_ofReal,
          ofReal_neg]
        linear_combination (-(w.re : ℂ)) * hp' - (w.im : ℂ) * hq'
      obtain ⟨c', hV, hE⟩ := str.equiv_ref hB hσ (by simp) hiv
      obtain ⟨w, hw⟩ := hnorm1 _ hV
      exact ⟨w, hE.symm.trans hw⟩
    · have hq' : v * conj q = p := by
        rw [← hp']; simp only [map_mul, conj_conj]
        linear_combination p * hvv
      have hiv : ∀ w, lam p q (I * conj w) = v * conj (lam p q w) := by
        intro w
        simp only [lam, mul_re, mul_im, I_re, I_im, conj_re, conj_im, map_add, map_mul,
          Complex.conj_ofReal, zero_mul, one_mul, mul_neg, sub_neg_eq_add, zero_add,
          neg_zero]
        linear_combination (-(w.re : ℂ)) * hp' - (w.im : ℂ) * hq'
      obtain ⟨c', hV, hE⟩ := str.equiv_ref hB hσ (by simp) hiv
      obtain ⟨w, hw⟩ := hnormI _ hV
      exact ⟨w, hE.symm.trans hw⟩
  · have hno : ∀ u b, ref u b ∉ S := fun u b h => href ⟨u, b, h⟩
    obtain ⟨p, q, hp, hq, hind, hspan⟩ := exists_basis hS.T_disc hS.T_rank2
    have str := rotStr_of_basis hS hn hmem hp hq hind hspan
    have hE := str.equiv_rot hB hno
    rw [← h0] at hE
    exact ⟨w0, hE.symm⟩

/-- **Upper bound.** Every plane group is conjugate to one of the 17 standard models. -/
theorem classify (hS : IsPGroup S) : ∃ w : WG, SEquiv S (std w) := by
  obtain ⟨a, haT, ha0, hmin⟩ := hS.exists_shortest
  rcases hS.rot_cases with ⟨hI, z0, hmem⟩ | ⟨hI, hω, z0, hmem⟩ | ⟨hI, hω, h2, z0, hmem⟩ |
    ⟨hI, hω, h2, z0, hmem⟩ | ⟨hI, hω, h2, z0, hmem⟩
  · have str := rotStr_of_cover hS hmem haT ha0 hmin (fun t ht => hS.hasRot_T hI ht) cover_I
    exact classify_mul hS base_sq4 ha0 str .p4 rfl (fun v c => norm_sq4)
  · have str := rotStr_of_cover hS hmem haT ha0 hmin (fun t ht => hS.hasRot_T hω ht) cover_ω
    exact classify_mul hS base_hex6 ha0 str .p6 rfl (fun v c => norm_hex6)
  · have hτ : ∀ t ∈ hS.T, ω * t ∈ hS.T := by
      intro t ht
      have h3 := hS.T.neg_mem (hS.hasRot_T h2 (hS.hasRot_T h2 ht))
      have e : -((ω - 1) * ((ω - 1) * t)) = ω * t := by linear_combination (-t) * ωm1_sq
      rwa [e] at h3
    have str := rotStr_of_cover hS hmem haT ha0 hmin hτ cover_ω
    exact classify_mul hS base_hex3 ha0 str .p3 rfl (fun v c => norm_hex3)
  · exact classify_small hS (Or.inr rfl) hmem base_sq2 .p2 rfl (fun c => norm_sq2_one)
      (fun c => norm_sq2_I)
  · exact classify_small hS (Or.inl rfl) hmem base_sq1 .p1 rfl (fun c => norm_sq1_one)
      (fun c => norm_sq1_I)

end

end Submission.Plane
