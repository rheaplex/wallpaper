import Submission.Invariants

/-!
# Lower bound: the seventeen standard models are pairwise non-conjugate
-/

namespace Submission.Plane

open Complex ComplexConjugate Submission.Lattice

noncomputable section

lemma rot_mem_std (w : WG) {u b : ℂ} : rot u b ∈ std w ↔ u ^ w.n = 1 ∧ b ∈ w.L := by
  unfold std
  rcases hr : w.r with _ | ⟨v, c⟩
  · exact (std_base w).rot_mem
  · exact (std_base w).rot_mem_model (std_valid w v c hr)

lemma ref_mem_std {w : WG} {v c : ℂ} (hr : w.r = some (v, c)) {x d : ℂ} :
    ref x d ∈ std w ↔ ∃ u b : ℂ, u ^ w.n = 1 ∧ b ∈ w.L ∧ x = u * v ∧ d = u * c + b := by
  unfold std
  rw [hr]
  exact (std_base w).ref_mem_model (std_valid w v c hr)

lemma ref_not_mem_std {w : WG} (hr : w.r = none) {x d : ℂ} : ref x d ∉ std w := by
  unfold std
  rw [hr]
  exact (std_base w).ref_not_mem_rotSet

lemma WG.n_cases (w : WG) : w.n = 1 ∨ w.n = 2 ∨ w.n = 4 ∨ w.n = 3 ∨ w.n = 6 := by
  cases w <;> simp [WG.n]

/-! ### Rotation order and presence of reflections -/

lemma R2_std (w : WG) : R2 (std w) ↔ (w.n = 2 ∨ w.n = 4 ∨ w.n = 6) := by
  rw [R2_iff (std_isPGroup w)]
  have h1 : (∃ b, rot (-1) b ∈ std w) ↔ (-1 : ℂ) ^ w.n = 1 :=
    ⟨fun ⟨b, h⟩ => ((rot_mem_std w).mp h).1,
      fun h => ⟨0, (rot_mem_std w).mpr ⟨h, w.L.zero_mem⟩⟩⟩
  rw [h1]
  rcases w.n_cases with h | h | h | h | h <;> rw [h] <;> norm_num

lemma E3_std (w : WG) : E3 (std w) ↔ (w.n = 3 ∨ w.n = 6) := by
  rw [E3_iff (std_isPGroup w)]
  have h1 : (∃ u b, rot u b ∈ std w ∧ u ^ 3 = 1 ∧ u ≠ 1) ↔
      ∃ u : ℂ, u ^ w.n = 1 ∧ u ^ 3 = 1 ∧ u ≠ 1 :=
    ⟨fun ⟨u, b, h, h3⟩ => ⟨u, ((rot_mem_std w).mp h).1, h3⟩,
      fun ⟨u, h, h3⟩ => ⟨u, 0, (rot_mem_std w).mpr ⟨h, w.L.zero_mem⟩, h3⟩⟩
  rw [h1]
  rcases w.n_cases with h | h | h | h | h <;> rw [h]
  · refine iff_of_false ?_ (by norm_num)
    rintro ⟨u, h1, h3, hne⟩; exact hne (by simpa using h1)
  · refine iff_of_false ?_ (by norm_num)
    rintro ⟨u, h2, h3, hne⟩; exact hne (by linear_combination h3 - u * h2)
  · refine iff_of_false ?_ (by norm_num)
    rintro ⟨u, h4, h3, hne⟩; exact hne (by linear_combination h4 - u * h3)
  · exact iff_of_true ⟨ω - 1, ωm1_cube, ωm1_cube, ωm1_ne_one⟩ (by norm_num)
  · exact iff_of_true ⟨ω - 1, ωm1_six, ωm1_cube, ωm1_ne_one⟩ (by norm_num)

lemma R4_std (w : WG) : R4 (std w) ↔ w.n = 4 := by
  rw [R4_iff (std_isPGroup w)]
  have h1 : (∃ u b, rot u b ∈ std w ∧ u * u = -1) ↔ ∃ u : ℂ, u ^ w.n = 1 ∧ u * u = -1 :=
    ⟨fun ⟨u, b, h, h3⟩ => ⟨u, ((rot_mem_std w).mp h).1, h3⟩,
      fun ⟨u, h, h3⟩ => ⟨u, 0, (rot_mem_std w).mpr ⟨h, w.L.zero_mem⟩, h3⟩⟩
  rw [h1]
  rcases w.n_cases with h | h | h | h | h <;> rw [h]
  · refine iff_of_false ?_ (by norm_num)
    rintro ⟨u, h1, h2⟩
    have hu : u = 1 := by simpa using h1
    subst hu; norm_num at h2
  · refine iff_of_false ?_ (by norm_num)
    rintro ⟨u, h1, h2⟩
    have : (2 : ℂ) = 0 := by linear_combination h2 - h1
    norm_num at this
  · exact iff_of_true ⟨I, I_four, I_mul_I⟩ rfl
  · refine iff_of_false ?_ (by norm_num)
    rintro ⟨u, h1, h2⟩
    have : (2 : ℂ) = 0 := by linear_combination (1 - u * (u - 1)) * h2 + (u - 1) * h1
    norm_num at this
  · refine iff_of_false ?_ (by norm_num)
    rintro ⟨u, h1, h2⟩
    have : (2 : ℂ) = 0 := by linear_combination (u ^ 4 - u ^ 2 + 1) * h2 - h1
    norm_num at this

lemma HasOp_std (w : WG) : HasOp (std w) ↔ w.r ≠ none := by
  rw [HasOp_iff (std_isPGroup w)]
  constructor
  · rintro ⟨v, c, h⟩ hr
    exact ref_not_mem_std hr h
  · intro hr
    rcases hr' : w.r with _ | ⟨v, c⟩
    · exact absurd hr' hr
    · exact ⟨v, c, (ref_mem_std hr').mpr ⟨1, 0, one_pow _, w.L.zero_mem, by ring, by ring⟩⟩

/-! ### Fine invariants on individual models -/

lemma conj_sq_elt (m n : ℤ) : conj ((m : ℂ) + n * I) = m - n * I := by
  simp [sub_eq_add_neg]

lemma two_ne : (2 : ℂ) ≠ 0 := by norm_num

/-- Square of the reflection `ref 1 (c + b)`-type elements never vanishes for a glide. -/
lemma M1_pm : M1 (std .pm) := by
  rw [M1_iff (std_isPGroup _)]
  exact ⟨1, 0, (ref_mem_std (w := .pm) (v := 1) (c := 0) rfl).mpr
    ⟨1, 0, one_pow _, Lsq.zero_mem, by ring, by ring⟩, by simp⟩

lemma I2_pm : ¬I2 (std .pm) := by
  rw [I2_iff (std_isPGroup _)]
  rintro ⟨x, d, hmem, h⟩
  obtain ⟨u, b, hu, ⟨m, n, rfl⟩, rfl, rfl⟩ :=
    (ref_mem_std (w := .pm) (v := 1) (c := 0) rfl).mp hmem
  have hu1 : u = 1 := by simpa [WG.n] using hu
  subst hu1
  refine h (m : ℂ) ((rot_mem_std _).mpr ⟨one_pow _, ⟨m, 0, by simp⟩⟩) ?_
  simp only [map_add, map_mul, map_one, map_zero, conj_I, map_intCast]
  ring

lemma M1_pg : ¬M1 (std .pg) := by
  rw [M1_iff (std_isPGroup _)]
  rintro ⟨x, d, hmem, h⟩
  obtain ⟨u, b, hu, ⟨m, n, rfl⟩, rfl, rfl⟩ :=
    (ref_mem_std (w := .pg) (v := 1) (c := 1 / 2) rfl).mp hmem
  have hu1 : u = 1 := by simpa [WG.n] using hu
  subst hu1
  simp only [map_add, map_mul, map_one, conj_half, conj_I, map_intCast] at h
  have := (sq_coeff (A := 2 * m + 1) (B := 0) (by push_cast; linear_combination h)).1
  omega

lemma M1_cm : M1 (std .cm) := by
  rw [M1_iff (std_isPGroup _)]
  exact ⟨I, 0, (ref_mem_std (w := .cm) (v := I) (c := 0) rfl).mpr
    ⟨1, 0, one_pow _, Lsq.zero_mem, by ring, by ring⟩, by simp⟩

lemma glide_I {w : WG} (hr : w.r = some (I, 0)) (hL : w.L = Lsq) : I2 (std w) := by
  rw [I2_iff (std_isPGroup _)]
  refine ⟨I, 1, (ref_mem_std hr).mpr
    ⟨1, 1, one_pow _, by rw [hL]; exact one_mem_latt I, by ring, by ring⟩, fun t ht h => ?_⟩
  have ht' := ((rot_mem_std _).mp ht).2
  rw [hL] at ht'
  obtain ⟨j, k, rfl⟩ := ht'
  rw [map_one] at h
  have := (sq_coeff (A := 2 * j - 1) (B := 2 * k - 1) (by push_cast; linear_combination -h)).1
  omega

lemma I2_cm : I2 (std .cm) := glide_I rfl rfl
lemma I2_cmm : I2 (std .cmm) := glide_I rfl rfl

lemma M1_pmm : M1 (std .pmm) := by
  rw [M1_iff (std_isPGroup _)]
  exact ⟨1, 0, (ref_mem_std (w := .pmm) (v := 1) (c := 0) rfl).mpr
    ⟨1, 0, one_pow _, Lsq.zero_mem, by ring, by ring⟩, by simp⟩

lemma I2_pmm : ¬I2 (std .pmm) := by
  rw [I2_iff (std_isPGroup _)]
  rintro ⟨x, d, hmem, h⟩
  obtain ⟨u, b, hu, ⟨m, n, rfl⟩, rfl, rfl⟩ :=
    (ref_mem_std (w := .pmm) (v := 1) (c := 0) rfl).mp hmem
  rcases pow_two_eq_one hu with rfl | rfl
  · refine h (m : ℂ) ((rot_mem_std _).mpr ⟨one_pow _, ⟨m, 0, by simp⟩⟩) ?_
    simp only [map_add, map_mul, map_one, map_zero, conj_I, map_intCast]
    ring
  · refine h ((n : ℂ) * I) ((rot_mem_std _).mpr ⟨one_pow _, ⟨0, n, by simp⟩⟩) ?_
    simp only [map_add, map_mul, map_one, map_zero, map_neg, conj_I, map_intCast]
    ring

lemma M1_pmg : M1 (std .pmg) := by
  rw [M1_iff (std_isPGroup _)]
  refine ⟨-1, -(1 / 2), (ref_mem_std (w := .pmg) (v := 1) (c := 1 / 2) rfl).mpr
    ⟨-1, 0, by norm_num [WG.n], Lsq.zero_mem, by ring, by ring⟩, ?_⟩
  rw [map_neg, conj_half]; ring

lemma I2_pmg : I2 (std .pmg) := by
  rw [I2_iff (std_isPGroup _)]
  refine ⟨1, 1 / 2, (ref_mem_std (w := .pmg) (v := 1) (c := 1 / 2) rfl).mpr
    ⟨1, 0, one_pow _, Lsq.zero_mem, by ring, by ring⟩, fun t ht h => ?_⟩
  obtain ⟨j, k, rfl⟩ := ((rot_mem_std _).mp ht).2
  rw [conj_half] at h
  have := (sq_coeff (A := 2 * j - 1) (B := 2 * k) (by push_cast; linear_combination -h)).1
  omega

lemma M2_pmg : ¬M2 (std .pmg) := by
  rw [M2_iff (std_isPGroup _)]
  have key : ∀ x d : ℂ, ref x d ∈ std .pmg → x * conj d + d = 0 → x = -1 := by
    intro x d hmem h
    obtain ⟨u, b, hu, ⟨m, n, rfl⟩, rfl, rfl⟩ :=
      (ref_mem_std (w := .pmg) (v := 1) (c := 1 / 2) rfl).mp hmem
    rcases pow_two_eq_one hu with rfl | rfl
    · exfalso
      simp only [map_add, map_mul, map_one, conj_half, conj_I, map_intCast] at h
      have := (sq_coeff (A := 2 * m + 1) (B := 0) (by push_cast; linear_combination h)).1
      omega
    · ring
  rintro ⟨x, d, x', d', h1, h2, e1, e2, e⟩
  obtain rfl := key x d h1 e1
  obtain rfl := key x' d' h2 e2
  norm_num at e

lemma M1_pgg : ¬M1 (std .pgg) := by
  rw [M1_iff (std_isPGroup _)]
  rintro ⟨x, d, hmem, h⟩
  obtain ⟨u, b, hu, ⟨m, n, rfl⟩, rfl, rfl⟩ :=
    (ref_mem_std (w := .pgg) (v := 1) (c := (1 + I) / 2) rfl).mp hmem
  rcases pow_two_eq_one hu with rfl | rfl
  · simp only [map_add, map_mul, map_one, conj_hI, conj_I, map_intCast] at h
    have := (sq_coeff (A := 2 * m + 1) (B := 0) (by push_cast; linear_combination h)).1
    omega
  · simp only [map_add, map_mul, map_one, map_neg, conj_hI, conj_I, map_intCast] at h
    have := (sq_coeff (A := 0) (B := 2 * n - 1) (by push_cast; linear_combination h)).2
    omega

lemma M1_cmm : M1 (std .cmm) := by
  rw [M1_iff (std_isPGroup _)]
  exact ⟨I, 0, (ref_mem_std (w := .cmm) (v := I) (c := 0) rfl).mpr
    ⟨1, 0, one_pow _, Lsq.zero_mem, by ring, by ring⟩, by simp⟩

lemma M2_cmm : M2 (std .cmm) := by
  rw [M2_iff (std_isPGroup _)]
  refine ⟨I, 0, -I, 0, (ref_mem_std (w := .cmm) (v := I) (c := 0) rfl).mpr
    ⟨1, 0, one_pow _, Lsq.zero_mem, by ring, by ring⟩,
    (ref_mem_std (w := .cmm) (v := I) (c := 0) rfl).mpr
    ⟨-1, 0, by norm_num [WG.n], Lsq.zero_mem, by ring, by ring⟩, by simp, by simp, ?_⟩
  rw [map_neg, conj_I, neg_neg]; exact I_mul_I

lemma M4_p4m : M4 (std .p4m) := by
  rw [M4_iff (std_isPGroup _)]
  refine ⟨1, 0, I, 0, (ref_mem_std (w := .p4m) (v := 1) (c := 0) rfl).mpr
    ⟨1, 0, one_pow _, Lsq.zero_mem, by ring, by ring⟩,
    (ref_mem_std (w := .p4m) (v := 1) (c := 0) rfl).mpr
    ⟨I, 0, I_four, Lsq.zero_mem, by ring, by ring⟩, by simp, by simp, ?_⟩
  rw [conj_I]; linear_combination I_sq

lemma M4_p4g : ¬M4 (std .p4g) := by
  rw [M4_iff (std_isPGroup _)]
  have key : ∀ x d : ℂ, ref x d ∈ std .p4g → x * conj d + d = 0 → x * x = -1 := by
    intro x d hmem h
    obtain ⟨u, b, hu, ⟨m, n, rfl⟩, rfl, rfl⟩ :=
      (ref_mem_std (w := .p4g) (v := 1) (c := (1 + I) / 2) rfl).mp hmem
    rcases pow_four_eq_one hu with rfl | rfl | rfl | rfl
    · exfalso
      simp only [map_add, map_mul, map_one, conj_hI, conj_I, map_intCast] at h
      have := (sq_coeff (A := 2 * m + 1) (B := 0) (by push_cast; linear_combination h)).1
      omega
    · exfalso
      simp only [map_add, map_mul, map_one, map_neg, conj_hI, conj_I, map_intCast] at h
      have := (sq_coeff (A := 0) (B := 2 * n - 1) (by push_cast; linear_combination h)).2
      omega
    · linear_combination I_sq
    · linear_combination I_sq
  rintro ⟨x, d, x', d', h1, h2, e1, e2, e⟩
  have hx := key x d h1 e1
  have hx' := key x' d' h2 e2
  have hc : conj x' * conj x' = -1 := by rw [← map_mul, hx']; simp
  have : (2 : ℂ) = 0 := by linear_combination e - (conj x' * conj x') * hx + hc
  norm_num at this

lemma J_p3m1 : J (std .p3m1) := by
  rw [J_iff (std_isPGroup _)]
  intro u b hmem hu3 hne
  obtain ⟨-, ⟨j, k, rfl⟩⟩ := (rot_mem_std _).mp hmem
  rcases pow_three_eq_one hu3 with rfl | rfl | rfl
  · exact absurd rfl hne
  · refine ⟨-1, ((j + k : ℤ) : ℂ), (ref_mem_std (w := .p3m1) (v := -1) (c := 0) rfl).mpr
      ⟨1, ((j + k : ℤ) : ℂ), one_pow _, ⟨j + k, 0, by simp⟩, by ring, by ring⟩, ?_, ?_⟩
    · simp only [map_intCast]; ring
    · simp only [map_add, map_sub, map_mul, map_neg, map_one, map_intCast, ω_conj]
      push_cast
      linear_combination (k : ℂ) * ω_sq
  · refine ⟨-1, ((j : ℤ) : ℂ), (ref_mem_std (w := .p3m1) (v := -1) (c := 0) rfl).mpr
      ⟨1, ((j : ℤ) : ℂ), one_pow _, ⟨j, 0, by simp⟩, by ring, by ring⟩, ?_, ?_⟩
    · simp only [map_intCast]; ring
    · simp only [map_add, map_sub, map_mul, map_neg, map_one, map_intCast, ω_conj]
      linear_combination (-(k : ℂ)) * ω_sq

lemma J_p31m : ¬J (std .p31m) := by
  rw [J_iff (std_isPGroup _)]
  intro h
  obtain ⟨x, d, hmem, e1, e2⟩ := h (ω - 1) 1
    ((rot_mem_std _).mpr ⟨ωm1_cube, one_mem_latt ω⟩) ωm1_cube ωm1_ne_one
  obtain ⟨u, b, hu, ⟨j, k, rfl⟩, rfl, rfl⟩ :=
    (ref_mem_std (w := .p31m) (v := 1) (c := 0) rfl).mp hmem
  rcases pow_three_eq_one hu with rfl | rfl | rfl
  · simp only [map_add, map_sub, map_mul, map_one, map_zero, map_intCast, ω_conj] at e1 e2
    have h1 := (hex_coeff (A := 2 * j + k) (B := 0) (by push_cast; linear_combination e1)).1
    have h2 := (hex_coeff (A := 1 + j - k) (B := -1 - j + k)
      (by push_cast; linear_combination e2 - (k : ℂ) * ω_sq)).1
    omega
  · simp only [map_add, map_sub, map_mul, map_neg, map_one, map_zero, map_intCast, ω_conj]
      at e1 e2
    have h1 := (hex_coeff (A := j - k) (B := k - j)
      (by push_cast; linear_combination e1 - (k : ℂ) * ω_sq)).1
    have h2 := (hex_coeff (A := 0) (B := j + 2 * k - 2)
      (by push_cast; linear_combination e2 - (1 - k : ℂ) * ω_cube - (j + k - 1 : ℂ) * ω_sq)).2
    omega
  · simp only [map_add, map_sub, map_mul, map_one, map_zero, map_intCast, ω_conj] at e1 e2
    have h1 := (hex_coeff (A := 0) (B := j + 2 * k)
      (by push_cast; linear_combination e1 + (k : ℂ) * ω_sq)).2
    have h2 := (hex_coeff (A := 2 * j + k - 1) (B := 0)
      (by push_cast; linear_combination e2 + (-ω + j + k - k * ω : ℂ) * ω_sq)).1
    omega

/-- **Lower bound.** Distinct standard models are not conjugate. -/
theorem std_inj {w w' : WG} (h : SEquiv (std w) (std w')) : w = w' := by
  obtain ⟨φ, hφ⟩ := h.image
  have h2 : R2 (std w') ↔ R2 (std w) := by rw [hφ]; exact R2_cj φ _
  have h3 : E3 (std w') ↔ E3 (std w) := by rw [hφ]; exact E3_cj φ _
  have h4 : R4 (std w') ↔ R4 (std w) := by rw [hφ]; exact R4_cj φ _
  have hop : HasOp (std w') ↔ HasOp (std w) := by rw [hφ]; exact HasOp_cj φ _
  have hM1 : M1 (std w') ↔ M1 (std w) := by rw [hφ]; exact M1_cj φ _
  have hI2 : I2 (std w') ↔ I2 (std w) := by rw [hφ]; exact I2_cj φ _
  have hM2 : M2 (std w') ↔ M2 (std w) := by rw [hφ]; exact M2_cj φ _
  have hM4 : M4 (std w') ↔ M4 (std w) := by rw [hφ]; exact M4_cj φ _
  have hJ : J (std w') ↔ J (std w) := by rw [hφ]; exact J_cj φ _
  rw [R2_std, R2_std] at h2
  rw [E3_std, E3_std] at h3
  rw [R4_std, R4_std] at h4
  rw [HasOp_std, HasOp_std] at hop
  clear hφ h
  cases w <;> cases w' <;> try rfl
  all_goals exfalso
  all_goals simp [WG.n] at h2
  all_goals simp [WG.n] at h3
  all_goals simp [WG.n] at h4
  all_goals simp [WG.r] at hop
  all_goals try simp [M1_pm, M1_pg, M1_cm, M1_pmm, M1_pmg, M1_pgg, M1_cmm] at hM1
  all_goals try simp [I2_pm, I2_cm, I2_pmm, I2_pmg, I2_cmm] at hI2
  all_goals try simp [M2_pmg, M2_cmm] at hM2
  all_goals try simp [M4_p4m, M4_p4g] at hM4
  all_goals simp [J_p3m1, J_p31m] at hJ

end

end Submission.Plane
