import Submission.Rotations

/-!
# Normalising the reflection of a model

Every valid model `rotSet n L ∪ refSet n L v c` on the square or hexagonal lattice is
conjugate to one of the seventeen standard models.
-/

namespace Submission.Plane

open Complex ComplexConjugate Submission.Lattice

noncomputable section

/-- Changing the generating reflection within its coset does not change the model. -/
lemma refSet_change {n : ℕ} {L : AddSubgroup ℂ} (hB : Base n L) {u b : ℂ} (hu : u ^ n = 1)
    (hb : b ∈ L) (v c : ℂ) : refSet n L (u * v) (u * c + b) = refSet n L v c := by
  have huu := mul_conj_of_norm_one (hB.norm_one hu)
  ext f
  constructor
  · rintro ⟨u', b', hu', hb', rfl⟩
    exact ⟨u' * u, u' * b + b', by rw [mul_pow, hu', hu, one_mul],
      L.add_mem (hB.smul u' hu' _ hb) hb', ref_congr (by ring) (by ring)⟩
  · rintro ⟨u', b', hu', hb', rfl⟩
    have hr : (u' * conj u) ^ n = 1 := by rw [mul_pow, hu', Base.conj_pow hu, one_mul]
    refine ⟨u' * conj u, b' - u' * conj u * b, hr, L.sub_mem hb' (hB.smul _ hr _ hb),
      ref_congr ?_ ?_⟩
    · linear_combination (-(u' * v)) * huu
    · linear_combination (-(u' * c)) * huu

lemma refSet_add {n : ℕ} {L : AddSubgroup ℂ} (hB : Base n L) {b : ℂ} (hb : b ∈ L) (v c : ℂ) :
    refSet n L v (c + b) = refSet n L v c := by
  have := refSet_change hB (one_pow n) hb v c
  simpa using this

lemma valid_of_mul {n : ℕ} {L : AddSubgroup ℂ} (hB : Base n L) {u b v c : ℂ} (hu : u ^ n = 1)
    (hb : b ∈ L) (hV : Valid n L (u * v) (u * c + b)) : Valid n L v c := by
  have hun := hB.norm_one hu
  have huu := mul_conj_of_norm_one hun
  have hcu := Base.conj_pow hu
  have h5 : ∀ u' : ℂ, u' ^ n = 1 → (1 - u') * c ∈ L := by
    intro u' hu'
    have h1 := hV.h5 u' hu'
    have h2 : (1 - u') * b ∈ L := by
      rw [sub_mul, one_mul]; exact L.sub_mem hb (hB.smul u' hu' _ hb)
    have h3 := hB.smul _ hcu _ (L.sub_mem h1 h2)
    have e : conj u * ((1 - u') * (u * c + b) - (1 - u') * b) = (1 - u') * c := by
      linear_combination ((1 - u') * c) * huu
    rwa [e] at h3
  refine ⟨?_, fun b' hb' => ?_, h5, ?_⟩
  · have := hV.norm; rwa [norm_mul, hun, one_mul] at this
  · have h1 := hB.smul _ hcu _ (hV.cj b' hb')
    have e : conj u * (u * v * conj b') = v * conj b' := by
      linear_combination (v * conj b') * huu
    rwa [e] at h1
  · have h1 := hV.h6
    have h2 := hV.cj b hb
    have h3 := L.sub_mem (L.sub_mem h1 h2) hb
    have h4 := L.add_mem h3 (h5 u hu)
    have e : u * v * conj (u * c + b) + (u * c + b) - u * v * conj b - b + (1 - u) * c
        = v * conj c + c := by
      simp only [map_add, map_mul]
      linear_combination (v * conj c) * huu
    rwa [e] at h4

/-- Moving the reflection's linear part into standard position. -/
lemma reduce_v {n : ℕ} {L : AddSubgroup ℂ} (hB : Base n L) {u v c : ℂ} (hu : u ^ n = 1)
    (hV : Valid n L (u * v) c) :
    Valid n L v (conj u * c) ∧ refSet n L (u * v) c = refSet n L v (conj u * c) := by
  have huu := mul_conj_of_norm_one (hB.norm_one hu)
  have e2 : u * (conj u * c) + 0 = c := by linear_combination c * huu
  refine ⟨valid_of_mul hB hu L.zero_mem (by rw [e2]; exact hV), ?_⟩
  have := refSet_change hB hu L.zero_mem v (conj u * c)
  rwa [e2] at this

lemma valid_shift {n : ℕ} {L : AddSubgroup ℂ} {v c w0 : ℂ} (hV : Valid n L v c)
    (hw : ∀ u : ℂ, u ^ n = 1 → (1 - u) * w0 ∈ L) : Valid n L v (c + w0 - v * conj w0) := by
  have hvv := mul_conj_of_norm_one hV.norm
  refine ⟨hV.norm, hV.cj, fun u hu => ?_, ?_⟩
  · have h1 := hV.h5 u hu
    have h2 := hw u hu
    have h3 := hV.cj _ (hw _ (Base.conj_pow hu))
    have e : (1 - u) * (c + w0 - v * conj w0)
        = (1 - u) * c + (1 - u) * w0 - v * conj ((1 - conj u) * w0) := by
      simp only [map_mul, map_sub, map_one, conj_conj]; ring
    rw [e]
    exact L.sub_mem (L.add_mem h1 h2) h3
  · have e : v * conj (c + w0 - v * conj w0) + (c + w0 - v * conj w0) = v * conj c + c := by
      simp only [map_add, map_sub, map_mul, conj_conj]
      linear_combination (-w0) * hvv
    rw [e]; exact hV.h6

/-- Moving the origin to another rotation centre. -/
theorem equiv_shift {n : ℕ} {L : AddSubgroup ℂ} (hB : Base n L) {v c w0 : ℂ}
    (hV : Valid n L v c) (hw : ∀ u : ℂ, u ^ n = 1 → (1 - u) * w0 ∈ L) :
    SEquiv (rotSet n L ∪ refSet n L v c)
      (rotSet n L ∪ refSet n L v (c + w0 - v * conj w0)) := by
  have hV' := valid_shift hV hw
  refine equiv_of_gen (hB.model_isPGroup hV) (hB.model_isPGroup hV')
    (AffineEquiv.constVAdd ℝ ℂ w0) ?_ ?_ (Or.inr ?_)
  · intro u b hub
    obtain ⟨hu, hb⟩ := (hB.rot_mem_model hV).mp hub
    refine ⟨rot u (b + (1 - u) * w0),
      (hB.rot_mem_model hV').mpr ⟨hu, L.add_mem hb (hw u hu)⟩, fun z => ?_⟩
    simp only [AffineEquiv.constVAdd_apply, vadd_eq_add, rot_apply]; ring
  · intro u b hub
    obtain ⟨hu, hb⟩ := (hB.rot_mem_model hV').mp hub
    refine ⟨rot u (b - (1 - u) * w0),
      (hB.rot_mem_model hV).mpr ⟨hu, L.sub_mem hb (hw u hu)⟩, fun z => ?_⟩
    simp only [AffineEquiv.constVAdd_apply, vadd_eq_add, rot_apply]; ring
  · refine ⟨v, c, v, c + w0 - v * conj w0, Or.inr ⟨1, 0, one_pow n, L.zero_mem, by simp⟩,
      Or.inr ⟨1, 0, one_pow n, L.zero_mem, by simp⟩, fun z => ?_⟩
    simp only [AffineEquiv.constVAdd_apply, vadd_eq_add, ref_apply, map_add]; ring

lemma I_mem_sq : I ∈ Lsq := tau_mem_latt I

lemma valid_Ihalf : Valid 2 Lsq 1 (I / 2) :=
  ⟨by simp, cj_sq_one, fun u hu => by
    rcases pow_two_eq_one hu with rfl | rfl
    · simp
    · exact ⟨0, 1, by push_cast; ring⟩,
    ⟨0, 0, by rw [map_div₀, conj_I, conj_two]; push_cast; ring⟩⟩

/-- Quarter turn exchanging the two axes of `pmg`. -/
theorem equiv_mulI :
    SEquiv (rotSet 2 Lsq ∪ refSet 2 Lsq 1 (I / 2)) (rotSet 2 Lsq ∪ refSet 2 Lsq 1 (1 / 2)) := by
  have hI0 : (I : ℂ) ≠ 0 := I_ne_zero
  refine equiv_of_gen (base_sq2.model_isPGroup valid_Ihalf) (base_sq2.model_isPGroup valid_pmg)
    (bAff I (I * I) 0 (ind_mul hI0)) ?_ ?_ (Or.inr ?_)
  · intro u b hub
    obtain ⟨hu, hb⟩ := (base_sq2.rot_mem_model valid_Ihalf).mp hub
    refine ⟨rot u (I * b), (base_sq2.rot_mem_model valid_pmg).mpr ⟨hu, I_mul_mem_sq hb⟩,
      fun z => ?_⟩
    simp only [bAff_apply, lam_mul, rot_apply]; ring
  · intro u b hub
    obtain ⟨hu, hb⟩ := (base_sq2.rot_mem_model valid_pmg).mp hub
    refine ⟨rot u (-(I * b)),
      (base_sq2.rot_mem_model valid_Ihalf).mpr ⟨hu, Lsq.neg_mem (I_mul_mem_sq hb)⟩,
      fun z => ?_⟩
    simp only [bAff_apply, lam_mul, rot_apply]
    linear_combination (-b) * I_sq
  · refine ⟨1, I / 2, -1, -(1 / 2), Or.inr ⟨1, 0, by norm_num, Lsq.zero_mem, by simp⟩,
      Or.inr ⟨-1, 0, by norm_num, Lsq.zero_mem, by simp⟩, fun z => ?_⟩
    simp only [bAff_apply, lam_mul, ref_apply, add_zero, map_mul, conj_I]
    linear_combination (1 / 2 : ℂ) * I_sq

/-! ### Square lattice -/

lemma sq_coeff {A B : ℤ} (h : (A : ℂ) + B * I = 0) : A = 0 ∧ B = 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp at hre him
  exact ⟨hre, him⟩

theorem norm_sq1_one {c : ℂ} (hV : Valid 1 Lsq 1 c) :
    ∃ w : WG, SEquiv (rotSet 1 Lsq ∪ refSet 1 Lsq 1 c) (std w) := by
  obtain ⟨m, n, hmn⟩ := hV.h6
  have hx : 2 * c.re = m := by
    have := congrArg Complex.re hmn
    simp at this; linarith
  have hw : ∀ u : ℂ, u ^ 1 = 1 → (1 - u) * (((-(c.im / 2) : ℝ) : ℂ) * I) ∈ Lsq := by
    intro u hu; rw [pow_one] at hu; rw [hu]; simp [Lsq.zero_mem]
  have S1 := equiv_shift base_sq1 hV hw
  have hc1 : c + ((-(c.im / 2) : ℝ) : ℂ) * I - 1 * conj (((-(c.im / 2) : ℝ) : ℂ) * I)
      = (((m : ℝ) / 2 : ℝ) : ℂ) := by
    have hcw : conj (((-(c.im / 2) : ℝ) : ℂ) * I) = -(((-(c.im / 2) : ℝ) : ℂ) * I) := by
      rw [map_mul, Complex.conj_ofReal, conj_I]; ring
    rw [hcw]
    apply Complex.ext
    · simp; linarith
    · simp; ring
  rw [hc1] at S1
  rcases Int.even_or_odd' m with ⟨j, rfl | rfl⟩
  · rw [show ((((2 * j : ℤ) : ℝ) / 2 : ℝ) : ℂ) = 0 + (j : ℂ) by push_cast; ring,
      refSet_add base_sq1 ⟨j, 0, by simp⟩] at S1
    exact ⟨.pm, S1⟩
  · rw [show ((((2 * j + 1 : ℤ) : ℝ) / 2 : ℝ) : ℂ) = 1 / 2 + (j : ℂ) by push_cast; ring,
      refSet_add base_sq1 ⟨j, 0, by simp⟩] at S1
    exact ⟨.pg, S1⟩

theorem norm_sq1_I {c : ℂ} (hV : Valid 1 Lsq I c) :
    ∃ w : WG, SEquiv (rotSet 1 Lsq ∪ refSet 1 Lsq I c) (std w) := by
  obtain ⟨m, n, hmn⟩ := hV.h6
  have hx : c.re + c.im = m := by
    have := congrArg Complex.re hmn
    simp at this; linarith
  have hw : ∀ u : ℂ, u ^ 1 = 1 → (1 - u) * ((-c.re : ℝ) : ℂ) ∈ Lsq := by
    intro u hu; rw [pow_one] at hu; rw [hu]; simp [Lsq.zero_mem]
  have S1 := equiv_shift base_sq1 hV hw
  have hc1 : c + ((-c.re : ℝ) : ℂ) - I * conj ((-c.re : ℝ) : ℂ) = 0 + ((0 : ℤ) + (m : ℂ) * I) := by
    rw [Complex.conj_ofReal]
    apply Complex.ext
    · simp
    · simp; linarith
  rw [hc1, refSet_add base_sq1 ⟨0, m, rfl⟩] at S1
  exact ⟨.cm, S1⟩

theorem norm_sq2_one {c : ℂ} (hV : Valid 2 Lsq 1 c) :
    ∃ w : WG, SEquiv (rotSet 2 Lsq ∪ refSet 2 Lsq 1 c) (std w) := by
  obtain ⟨m, n, hmn⟩ := hV.h5 (-1) (by norm_num)
  have hc : c = ((m : ℂ) + n * I) / 2 := by linear_combination (1 / 2 : ℂ) * hmn
  rcases Int.even_or_odd' m with ⟨j, rfl | rfl⟩ <;>
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have e : c = 0 + ((j : ℂ) + k * I) := by rw [hc]; push_cast; ring
    rw [e, refSet_add base_sq2 ⟨j, k, rfl⟩]
    exact ⟨.pmm, SEquiv.refl _⟩
  · have e : c = I / 2 + ((j : ℂ) + k * I) := by rw [hc]; push_cast; ring
    rw [e, refSet_add base_sq2 ⟨j, k, rfl⟩]
    exact ⟨.pmg, equiv_mulI⟩
  · have e : c = 1 / 2 + ((j : ℂ) + k * I) := by rw [hc]; push_cast; ring
    rw [e, refSet_add base_sq2 ⟨j, k, rfl⟩]
    exact ⟨.pmg, SEquiv.refl _⟩
  · have e : c = (1 + I) / 2 + ((j : ℂ) + k * I) := by rw [hc]; push_cast; ring
    rw [e, refSet_add base_sq2 ⟨j, k, rfl⟩]
    exact ⟨.pgg, SEquiv.refl _⟩

theorem norm_sq2_I {c : ℂ} (hV : Valid 2 Lsq I c) :
    ∃ w : WG, SEquiv (rotSet 2 Lsq ∪ refSet 2 Lsq I c) (std w) := by
  obtain ⟨m, n, hmn⟩ := hV.h5 (-1) (by norm_num)
  have hc : c = ((m : ℂ) + n * I) / 2 := by linear_combination (1 / 2 : ℂ) * hmn
  obtain ⟨m', n', hmn'⟩ := hV.h6
  have hcc : conj c = ((m : ℂ) - n * I) / 2 := by
    rw [hc, map_div₀, conj_two, map_add, map_mul, conj_I, map_intCast, map_intCast]; ring
  have hpar : m + n = 2 * m' := by
    rw [hcc, hc] at hmn'
    have hz : ((m + n - 2 * m' : ℤ) : ℂ) + ((m + n - 2 * n' : ℤ) : ℂ) * I = 0 := by
      push_cast
      linear_combination 2 * hmn' + (n : ℂ) * I_sq
    have := (sq_coeff hz).1
    omega
  rcases Int.even_or_odd' m with ⟨j, rfl | rfl⟩ <;>
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have e : c = 0 + ((j : ℂ) + k * I) := by rw [hc]; push_cast; ring
    rw [e, refSet_add base_sq2 ⟨j, k, rfl⟩]
    exact ⟨.cmm, SEquiv.refl _⟩
  · omega
  · omega
  · have hw : ∀ u : ℂ, u ^ 2 = 1 → (1 - u) * (1 / 2 : ℂ) ∈ Lsq := by
      intro u hu
      rcases pow_two_eq_one hu with rfl | rfl
      · simp [Lsq.zero_mem]
      · exact ⟨1, 0, by norm_num⟩
    have S1 := equiv_shift base_sq2 hV hw
    have e : c + 1 / 2 - I * conj (1 / 2 : ℂ) = 0 + (((j + 1 : ℤ) : ℂ) + (k : ℂ) * I) := by
      rw [hc, conj_half]; push_cast; ring
    rw [e, refSet_add base_sq2 ⟨j + 1, k, rfl⟩] at S1
    exact ⟨.cmm, S1⟩

theorem norm_sq4_one {c : ℂ} (hV : Valid 4 Lsq 1 c) :
    ∃ w : WG, SEquiv (rotSet 4 Lsq ∪ refSet 4 Lsq 1 c) (std w) := by
  obtain ⟨j, k, hjk⟩ := hV.h5 I I_four
  have hc : c = (((j - k : ℤ) : ℂ) + ((j + k : ℤ) : ℂ) * I) / 2 := by
    push_cast
    linear_combination ((1 + I) / 2) * hjk + ((c + k) / 2) * I_sq
  rcases Int.even_or_odd' (j - k) with ⟨a, ha | ha⟩
  · have e : c = 0 + ((a : ℂ) + ((a + k : ℤ) : ℂ) * I) := by
      rw [hc, ha, show j + k = 2 * (a + k) by omega]; push_cast; ring
    rw [e, refSet_add base_sq4 ⟨a, a + k, rfl⟩]
    exact ⟨.p4m, SEquiv.refl _⟩
  · have e : c = (1 + I) / 2 + ((a : ℂ) + ((a + k : ℤ) : ℂ) * I) := by
      rw [hc, ha, show j + k = 2 * (a + k) + 1 by omega]; push_cast; ring
    rw [e, refSet_add base_sq4 ⟨a, a + k, rfl⟩]
    exact ⟨.p4g, SEquiv.refl _⟩

lemma sq_units {v : ℂ} (hv : v ∈ Lsq) (hn : ‖v‖ = 1) : v ^ 4 = 1 := by
  obtain ⟨m, n, rfl⟩ := hv
  have h1 : (m : ℝ) * m + n * n = 1 := by
    have := Complex.normSq_eq_norm_sq ((m : ℂ) + n * I)
    rw [hn] at this
    simp [Complex.normSq_apply] at this
    linarith
  have h2 : m * m + n * n = 1 := by exact_mod_cast h1
  have hm1 : m ≤ 1 := by nlinarith [mul_self_nonneg n]
  have hm2 : -1 ≤ m := by nlinarith [mul_self_nonneg n]
  have hn1 : n ≤ 1 := by nlinarith [mul_self_nonneg m]
  have hn2 : -1 ≤ n := by nlinarith [mul_self_nonneg m]
  interval_cases m <;> interval_cases n <;>
    first
      | (exfalso; omega)
      | (norm_num [I_four, negI_four])

theorem norm_sq4 {v c : ℂ} (hV : Valid 4 Lsq v c) :
    ∃ w : WG, SEquiv (rotSet 4 Lsq ∪ refSet 4 Lsq v c) (std w) := by
  have hvL : v ∈ Lsq := by simpa using hV.cj 1 (one_mem_latt I)
  have hv4 := sq_units hvL hV.norm
  obtain ⟨hV', hset⟩ := reduce_v (v := 1) base_sq4 hv4 (by rw [mul_one]; exact hV)
  rw [mul_one] at hset
  rw [hset]
  exact norm_sq4_one hV'

/-! ### Hexagonal lattice -/

lemma two_sub_ω_ne : (2 : ℂ) - ω ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp only [sub_re, re_ofNat, ω_re, zero_re] at this
  norm_num at this

lemma hex_coeff {A B : ℤ} (h : (A : ℂ) + B * ω = 0) : A = 0 ∧ B = 0 := by
  have him := congrArg Complex.im h
  simp only [add_im, intCast_im, mul_im, intCast_re, zero_mul, add_zero, zero_add,
    zero_im] at him
  have hB : (B : ℝ) = 0 := by
    rcases mul_eq_zero.mp him with h' | h'
    · exact h'
    · exact absurd h' ω_im_ne
  have hB' : B = 0 := by exact_mod_cast hB
  subst hB'
  have hA : (A : ℂ) = 0 := by simpa using h
  exact ⟨by exact_mod_cast hA, rfl⟩

lemma hex_units {v : ℂ} (hv : v ∈ Lhex) (hn : ‖v‖ = 1) :
    v = 1 ∨ v = -1 ∨ v = ω ∨ v = -ω ∨ v = 1 - ω ∨ v = ω - 1 := by
  obtain ⟨m, n, rfl⟩ := hv
  have h1 : (m : ℝ) * m + m * n + n * n = 1 := by
    have := Complex.normSq_eq_norm_sq ((m : ℂ) + n * ω)
    rw [hn] at this
    simp [Complex.normSq_apply, ω_re, ω_im] at this
    nlinarith [sqrt3_sq]
  have h2 : m * m + m * n + n * n = 1 := by exact_mod_cast h1
  have hn1 : n ≤ 1 := by nlinarith [mul_self_nonneg (2 * m + n)]
  have hn2 : -1 ≤ n := by nlinarith [mul_self_nonneg (2 * m + n)]
  have hm1 : m ≤ 1 := by nlinarith [mul_self_nonneg (2 * n + m)]
  have hm2 : -1 ≤ m := by nlinarith [mul_self_nonneg (2 * n + m)]
  interval_cases m <;> interval_cases n <;>
    first
      | (exfalso; omega)
      | (refine Or.inl ?_; push_cast; first | done | ring1)
      | (refine Or.inr (Or.inl ?_); push_cast; first | done | ring1)
      | (refine Or.inr (Or.inr (Or.inl ?_)); push_cast; first | done | ring1)
      | (refine Or.inr (Or.inr (Or.inr (Or.inl ?_))); push_cast; first | done | ring1)
      | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))); push_cast; first | done | ring1)
      | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))); push_cast; first | done | ring1)

theorem norm_hex3_pos {c : ℂ} (hV : Valid 3 Lhex 1 c) :
    ∃ w : WG, SEquiv (rotSet 3 Lhex ∪ refSet 3 Lhex 1 c) (std w) := by
  obtain ⟨m, n, hmn⟩ := hV.h5 (ω - 1) ωm1_cube
  have hw : ∀ u : ℂ, u ^ 3 = 1 → (1 - u) * (((m - n : ℤ) : ℂ) * (1 + ω) / 3) ∈ Lhex := by
    intro u hu
    rcases pow_three_eq_one hu with rfl | rfl | rfl
    · simp [Lhex.zero_mem]
    · exact ⟨0, m - n, by push_cast; linear_combination ((m - n : ℂ) / 3) * ω_sq⟩
    · exact ⟨m - n, 0, by push_cast; linear_combination (-(m - n : ℂ) / 3) * ω_sq⟩
  have S1 := equiv_shift base_hex3 hV hw
  have hc1 : c + ((m - n : ℤ) : ℂ) * (1 + ω) / 3 - 1 * conj (((m - n : ℤ) : ℂ) * (1 + ω) / 3)
      = 0 + ((0 : ℤ) + (m : ℂ) * ω) := by
    have e3 : conj (3 : ℂ) = 3 := map_ofNat (starRingEnd ℂ) 3
    have hcw : conj (((m - n : ℤ) : ℂ) * (1 + ω) / 3) = ((m - n : ℤ) : ℂ) * (2 - ω) / 3 := by
      rw [map_div₀, map_mul, map_intCast, map_add, map_one, ω_conj, e3]; ring
    rw [hcw]
    apply mul_left_cancel₀ two_sub_ω_ne
    push_cast
    linear_combination hmn + (m - 2 * (m - n) / 3 : ℂ) * ω_sq
  rw [hc1, refSet_add base_hex3 ⟨0, m, rfl⟩] at S1
  exact ⟨.p31m, S1⟩

theorem norm_hex3_neg {c : ℂ} (hV : Valid 3 Lhex (-1) c) :
    ∃ w : WG, SEquiv (rotSet 3 Lhex ∪ refSet 3 Lhex (-1) c) (std w) := by
  obtain ⟨m, n, hmn⟩ := hV.h5 (ω - 1) ωm1_cube
  obtain ⟨j, k, hjk⟩ := hV.h6
  have h3c : 3 * c = ((m - n : ℤ) : ℂ) + ((m + 2 * n : ℤ) : ℂ) * ω := by
    apply mul_left_cancel₀ two_sub_ω_ne
    push_cast
    linear_combination 3 * hmn + (m + 2 * n : ℂ) * ω_sq
  have h3c' : 3 * conj c = ((m - n : ℤ) : ℂ) + ((m + 2 * n : ℤ) : ℂ) * (1 - ω) := by
    have := congrArg conj h3c
    have e3 : conj (3 : ℂ) = 3 := map_ofNat (starRingEnd ℂ) 3
    simpa only [map_mul, map_add, e3, map_intCast, ω_conj] using this
  have hz : ((-(m + 2 * n) - 3 * j : ℤ) : ℂ) + ((2 * (m + 2 * n) - 3 * k : ℤ) : ℂ) * ω = 0 := by
    push_cast at h3c h3c' ⊢
    linear_combination h3c' - h3c + 3 * hjk
  obtain ⟨hA, -⟩ := hex_coeff hz
  have e : c = 0 + (((-j - n : ℤ) : ℂ) + ((-j : ℤ) : ℂ) * ω) := by
    have hm : m = -3 * j - 2 * n := by omega
    subst hm
    push_cast at h3c ⊢
    linear_combination (1 / 3 : ℂ) * h3c
  rw [e, refSet_add base_hex3 ⟨-j - n, -j, rfl⟩]
  exact ⟨.p3m1, SEquiv.refl _⟩

theorem norm_hex3 {v c : ℂ} (hV : Valid 3 Lhex v c) :
    ∃ w : WG, SEquiv (rotSet 3 Lhex ∪ refSet 3 Lhex v c) (std w) := by
  have hvL : v ∈ Lhex := by simpa using hV.cj 1 (one_mem_latt ω)
  have hdec : ∃ u v₂ : ℂ, u ^ 3 = 1 ∧ (v₂ = 1 ∨ v₂ = -1) ∧ v = u * v₂ := by
    rcases hex_units hvL hV.norm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, 1, one_pow 3, Or.inl rfl, by ring⟩
    · exact ⟨1, -1, one_pow 3, Or.inr rfl, by ring⟩
    · exact ⟨-ω, -1, negω_cube, Or.inr rfl, by ring⟩
    · exact ⟨-ω, 1, negω_cube, Or.inl rfl, by ring⟩
    · exact ⟨ω - 1, -1, ωm1_cube, Or.inr rfl, by ring⟩
    · exact ⟨ω - 1, 1, ωm1_cube, Or.inl rfl, by ring⟩
  obtain ⟨u, v₂, hu, hv₂, rfl⟩ := hdec
  obtain ⟨hV', hset⟩ := reduce_v base_hex3 hu hV
  rw [hset]
  rcases hv₂ with rfl | rfl
  · exact norm_hex3_pos hV'
  · exact norm_hex3_neg hV'

theorem norm_hex6_one {c : ℂ} (hV : Valid 6 Lhex 1 c) :
    ∃ w : WG, SEquiv (rotSet 6 Lhex ∪ refSet 6 Lhex 1 c) (std w) := by
  have h1 := hV.h5 (-1) (by norm_num)
  have h2 := hV.h5 (ω - 1) ωm1_six
  have h3 := base_hex6.smul (1 - ω) omω_six _ (Lhex.sub_mem h1 h2)
  have e : (1 - ω) * ((1 - -1) * c - (1 - (ω - 1)) * c) = c := by
    linear_combination (-c) * ω_sq
  rw [e] at h3
  have e' : c = 0 + c := by ring
  rw [e', refSet_add base_hex6 h3]
  exact ⟨.p6m, SEquiv.refl _⟩

theorem norm_hex6 {v c : ℂ} (hV : Valid 6 Lhex v c) :
    ∃ w : WG, SEquiv (rotSet 6 Lhex ∪ refSet 6 Lhex v c) (std w) := by
  have hvL : v ∈ Lhex := by simpa using hV.cj 1 (one_mem_latt ω)
  have hv6 : v ^ 6 = 1 := by
    rcases hex_units hvL hV.norm with rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · norm_num
    · exact ω_six
    · exact negω_six
    · exact omω_six
    · exact ωm1_six
  obtain ⟨hV', hset⟩ := reduce_v (v := 1) base_hex6 hv6 (by rw [mul_one]; exact hV)
  rw [mul_one] at hset
  rw [hset]
  exact norm_hex6_one hV'

end

end Submission.Plane
