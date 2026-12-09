import Mathlib

/-!
# Discrete rank-two lattices in `ℂ`

Elementary structure theory: shortest vectors, generic bases, square and hexagonal
lattices, and bases adapted to a reflection.
-/

namespace Submission.Lattice

open Complex ComplexConjugate

noncomputable section

/-- Finitely many lattice points in every ball. -/
def Discrete (T : AddSubgroup ℂ) : Prop := ∀ r : ℝ, {t : ℂ | t ∈ T ∧ ‖t‖ ≤ r}.Finite

/-- Two `ℝ`-independent elements. -/
def Rank2 (T : AddSubgroup ℂ) : Prop := ∃ a b : ℂ, a ∈ T ∧ b ∈ T ∧ (conj a * b).im ≠ 0

lemma int_mul_mem {T : AddSubgroup ℂ} {a : ℂ} (h : a ∈ T) (m : ℤ) : (m : ℂ) * a ∈ T := by
  simpa [zsmul_eq_mul] using T.zsmul_mem h m

lemma exists_min {T : AddSubgroup ℂ} (hd : Discrete T) (P : ℂ → Prop) {t0 : ℂ}
    (h0 : t0 ∈ T) (hP : P t0) : ∃ a ∈ T, P a ∧ ∀ t ∈ T, P t → ‖a‖ ≤ ‖t‖ := by
  have hfin : {t : ℂ | (t ∈ T ∧ ‖t‖ ≤ ‖t0‖) ∧ P t}.Finite :=
    (hd ‖t0‖).subset (fun t ht => ht.1)
  obtain ⟨a, ha, hmin⟩ :=
    Set.exists_min_image _ (fun t : ℂ => ‖t‖) hfin ⟨t0, ⟨h0, le_rfl⟩, hP⟩
  refine ⟨a, ha.1.1, ha.2, fun t ht hPt => ?_⟩
  by_cases h : ‖t‖ ≤ ‖t0‖
  · exact hmin t ⟨⟨ht, h⟩, hPt⟩
  · exact (ha.1.2).trans (le_of_lt (not_le.mp h))

/-- A lattice vector parallel to a shortest vector is an integer multiple of it. -/
lemma int_mul_of_shortest {F : AddSubgroup ℂ} {a : ℂ} (haF : a ∈ F) (ha0 : a ≠ 0)
    (hmin : ∀ t ∈ F, t ≠ 0 → ‖a‖ ≤ ‖t‖) {t : ℂ} (ht : t ∈ F)
    (hpar : (conj a * t).im = 0) : ∃ k : ℤ, t = k * a := by
  set x : ℝ := (conj a * t).re / normSq a with hx
  have hn : normSq a ≠ 0 := by simpa [normSq_eq_zero] using ha0
  have hre : conj a * t = ((conj a * t).re : ℂ) := by
    apply Complex.ext <;> simp [hpar]
  have hxa : t = (x : ℂ) * a := by
    have h1 : (normSq a : ℂ) * t = ((conj a * t).re : ℂ) * a := by
      rw [← hre, ← Complex.mul_conj]; ring
    have hn' : (normSq a : ℂ) ≠ 0 := by exact_mod_cast hn
    have hxc : (x : ℂ) * a = ((conj a * t).re : ℂ) * a / (normSq a : ℂ) := by
      rw [hx]; push_cast; ring
    rw [hxc, eq_div_iff hn']
    linear_combination h1
  refine ⟨round x, ?_⟩
  by_contra hne
  have hd : t - (round x : ℂ) * a ∈ F := F.sub_mem ht (int_mul_mem haF _)
  have hd0 : t - (round x : ℂ) * a ≠ 0 := sub_ne_zero.mpr hne
  have h2 := hmin _ hd hd0
  have e : t - (round x : ℂ) * a = ((x - round x : ℝ) : ℂ) * a := by
    rw [hxa]; push_cast; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h2
  have h3 := abs_sub_round x
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  nlinarith

lemma cramer (a b t : ℂ) :
    ((conj a * b).im : ℂ) * t = -((conj b * t).im : ℂ) * a + ((conj a * t).im : ℂ) * b := by
  apply Complex.ext <;> simp <;> ring

lemma parallelogram (z w : ℂ) :
    normSq (z + w) + normSq (z - w) = 2 * normSq z + 2 * normSq w := by
  simp [normSq_apply]; ring

/-- Every discrete rank-two lattice has a `ℤ`-basis. -/
lemma exists_basis {T : AddSubgroup ℂ} (hd : Discrete T) (hr : Rank2 T) :
    ∃ p q : ℂ, p ∈ T ∧ q ∈ T ∧ (conj p * q).im ≠ 0 ∧
      ∀ t ∈ T, ∃ m n : ℤ, t = m * p + n * q := by
  obtain ⟨t1, t2, h1, h2, h12⟩ := hr
  have t1ne : t1 ≠ 0 := by rintro rfl; simp at h12
  obtain ⟨a, haT, ha0, hamin⟩ := exists_min hd (fun t => t ≠ 0) h1 t1ne
  have hex : ∃ t ∈ T, (conj a * t).im ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    obtain ⟨k1, hk1⟩ := int_mul_of_shortest haT ha0 hamin h1 (hcon _ h1)
    obtain ⟨k2, hk2⟩ := int_mul_of_shortest haT ha0 hamin h2 (hcon _ h2)
    apply h12
    rw [hk1, hk2]
    have : conj ((k1 : ℂ) * a) * ((k2 : ℂ) * a) = ((k1 * k2 * normSq a : ℝ) : ℂ) := by
      push_cast; rw [← Complex.mul_conj]; simp; ring
    rw [this]; exact Complex.ofReal_im _
  obtain ⟨t3, h3, h3im⟩ := hex
  obtain ⟨b, hbT, hbim, hbmin⟩ := exists_min hd (fun t => (conj a * t).im ≠ 0) h3 h3im
  have hb0 : b ≠ 0 := by rintro rfl; simp at hbim
  have hab : ‖a‖ ≤ ‖b‖ := hamin b hbT hb0
  refine ⟨a, b, haT, hbT, hbim, fun t ht => ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (conj a * b).im := ⟨_, rfl⟩
  rw [← hD] at hbim
  set x : ℝ := -(conj b * t).im / D with hx
  set y : ℝ := (conj a * t).im / D with hy
  have hxy : t = (x : ℂ) * a + (y : ℂ) * b := by
    have hc := cramer a b t
    rw [← hD] at hc
    have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hbim
    have e : (x : ℂ) * a + (y : ℂ) * b
        = (-((conj b * t).im : ℂ) * a + ((conj a * t).im : ℂ) * b) / (D : ℂ) := by
      rw [hx, hy]; push_cast; ring
    rw [e, eq_div_iff hD']
    linear_combination hc
  refine ⟨round x, round y, ?_⟩
  set d : ℂ := t - ((round x : ℂ) * a + (round y : ℂ) * b) with hd'
  have hdT : d ∈ T := T.sub_mem ht (T.add_mem (int_mul_mem haT _) (int_mul_mem hbT _))
  set x' : ℝ := x - round x with hx'
  set y' : ℝ := y - round y with hy'
  have hdxy : d = (x' : ℂ) * a + (y' : ℂ) * b := by
    rw [hd', hxy, hx', hy']; push_cast; ring
  have hx2 : x' ^ 2 ≤ 1 / 4 := by
    have := abs_sub_round x
    have h' := abs_le.mp this
    nlinarith [h'.1, h'.2]
  have hy2 : y' ^ 2 ≤ 1 / 4 := by
    have := abs_sub_round y
    have h' := abs_le.mp this
    nlinarith [h'.1, h'.2]
  have hna : 0 < normSq a := normSq_pos.mpr ha0
  have hnab : normSq a ≤ normSq b := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hab 2
  have hd0 : d = 0 := by
    by_contra hdne
    by_cases hpar : (conj a * d).im = 0
    · -- `d` is parallel to `a`, hence `y' = 0`
      have hy0 : y' = 0 := by
        have : (conj a * d).im = y' * D := by
          rw [hdxy, hD]
          have : conj a * ((x' : ℂ) * a + (y' : ℂ) * b)
              = (x' * normSq a : ℝ) + (y' : ℂ) * (conj a * b) := by
            push_cast; rw [← Complex.mul_conj]; ring
          rw [this]; simp
        rw [this] at hpar
        rcases mul_eq_zero.mp hpar with h | h
        · exact h
        · exact absurd h hbim
      have hle := hamin d hdT hdne
      rw [hdxy, hy0] at hle
      simp only [ofReal_zero, zero_mul, add_zero, norm_mul, Complex.norm_real,
        Real.norm_eq_abs] at hle
      have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      have : |x'| ≤ 1 / 2 := abs_sub_round x
      nlinarith
    · have hle := hbmin d hdT hpar
      have hsq : normSq b ≤ normSq d := by
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hy0 : y' ≠ 0 := by
        rintro h0
        apply hpar
        rw [hdxy, h0]
        have : conj a * ((x' : ℂ) * a + ((0 : ℝ) : ℂ) * b) = ((x' * normSq a : ℝ) : ℂ) := by
          push_cast; rw [← Complex.mul_conj]; ring
        rw [this]; exact Complex.ofReal_im _
      have hne : (x' : ℂ) * a - (y' : ℂ) * b ≠ 0 := by
        intro h0
        apply hbim
        have hb : b = ((x' / y' : ℝ) : ℂ) * a := by
          have hy0' : (y' : ℂ) ≠ 0 := by exact_mod_cast hy0
          have e : ((x' / y' : ℝ) : ℂ) * a = (x' : ℂ) * a / (y' : ℂ) := by
            push_cast; ring
          rw [e, eq_div_iff hy0']
          linear_combination -h0
        rw [hD, hb]
        have : conj a * (((x' / y' : ℝ) : ℂ) * a) = ((x' / y' * normSq a : ℝ) : ℂ) := by
          push_cast; rw [← Complex.mul_conj]; ring
        rw [this]; exact Complex.ofReal_im _
      have hpos : 0 < normSq ((x' : ℂ) * a - (y' : ℂ) * b) := normSq_pos.mpr hne
      have hpar := parallelogram ((x' : ℂ) * a) ((y' : ℂ) * b)
      rw [← hdxy] at hpar
      simp only [normSq_mul, normSq_ofReal] at hpar
      nlinarith [normSq_nonneg b]
  rw [hd', sub_eq_zero] at hd0
  exact hd0

/-- The primitive sixth root of unity `e^{iπ/3}`. -/
def ω : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

lemma ω_re : ω.re = 1 / 2 := rfl
lemma ω_im : ω.im = Real.sqrt 3 / 2 := rfl

lemma sqrt3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

lemma ω_sq : ω ^ 2 = ω - 1 := by
  apply Complex.ext
  · simp only [pow_two, mul_re, ω_re, ω_im, sub_re, one_re]; nlinarith [sqrt3_sq]
  · simp only [pow_two, mul_im, ω_re, ω_im, sub_im, one_im]; ring

lemma ω_conj : conj ω = 1 - ω := by
  apply Complex.ext
  · simp only [conj_re, ω_re, sub_re, one_re]; norm_num
  · simp only [conj_im, ω_im, sub_im, one_im]; ring

lemma ω_mul_conj : ω * conj ω = 1 := by
  rw [ω_conj]; linear_combination -ω_sq

lemma ω_ne_zero : ω ≠ 0 := by
  intro h; have := ω_mul_conj; rw [h] at this; simp at this

lemma ω_norm : ‖ω‖ = 1 := by
  have h : normSq ω = 1 := by
    have := ω_mul_conj
    rw [Complex.mul_conj] at this
    exact_mod_cast this
  rw [Complex.normSq_eq_norm_sq] at h
  have h0 := norm_nonneg ω
  nlinarith

lemma ω_im_pos : 0 < ω.im := by
  rw [ω_im]; positivity

lemma cover_I (w : ℂ) : ∃ m n : ℤ, normSq (w - (m + n * I)) < 1 := by
  refine ⟨round w.re, round w.im, ?_⟩
  have h1 := abs_le.mp (abs_sub_round w.re)
  have h2 := abs_le.mp (abs_sub_round w.im)
  simp only [normSq_apply, sub_re, add_re, intCast_re, mul_re, I_re, mul_zero, intCast_im,
    I_im, mul_one, sub_im, add_im, mul_im, add_zero, zero_add, sub_zero]
  nlinarith [h1.1, h1.2, h2.1, h2.2]

lemma cover_ω (w : ℂ) : ∃ m n : ℤ, normSq (w - (m + n * ω)) < 1 := by
  have hs : 0 < Real.sqrt 3 / 2 := by positivity
  refine ⟨round (w.re - (round (w.im / (Real.sqrt 3 / 2)) : ℝ) / 2),
    round (w.im / (Real.sqrt 3 / 2)), ?_⟩
  set n : ℤ := round (w.im / (Real.sqrt 3 / 2)) with hn
  set m : ℤ := round (w.re - (n : ℝ) / 2) with hm
  have h1 := abs_le.mp (abs_sub_round (w.re - (n : ℝ) / 2))
  have h2 := abs_le.mp (abs_sub_round (w.im / (Real.sqrt 3 / 2)))
  rw [← hm] at h1
  rw [← hn] at h2
  have him : w.im - n * (Real.sqrt 3 / 2)
      = (w.im / (Real.sqrt 3 / 2) - n) * (Real.sqrt 3 / 2) := by
    field_simp
  have hq : (w.im - n * (Real.sqrt 3 / 2)) ^ 2 ≤ 3 / 16 := by
    rw [him, mul_pow]
    have e : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by nlinarith [sqrt3_sq]
    rw [e]
    nlinarith [h2.1, h2.2]
  simp only [normSq_apply, sub_re, add_re, intCast_re, mul_re, ω_re, ω_im, intCast_im,
    sub_im, add_im, mul_im, zero_mul, sub_zero, zero_add, add_zero]
  nlinarith [h1.1, h1.2, hq]

/-- A lattice stable under multiplication by `τ` (with `ℤ[τ]` of covering radius `< 1`)
is `ℤ[τ] • a` for any shortest vector `a`. -/
lemma eq_lattice_of_cover {T : AddSubgroup ℂ} {a τ : ℂ} (haT : a ∈ T) (ha0 : a ≠ 0)
    (hmin : ∀ t ∈ T, t ≠ 0 → ‖a‖ ≤ ‖t‖) (hτ : τ * a ∈ T)
    (hc : ∀ w : ℂ, ∃ m n : ℤ, normSq (w - (m + n * τ)) < 1) :
    ∀ t ∈ T, ∃ m n : ℤ, t = (m + n * τ) * a := by
  intro t ht
  obtain ⟨m, n, h⟩ := hc (t / a)
  refine ⟨m, n, ?_⟩
  by_contra hne
  have hd : t - (m + n * τ) * a ∈ T := by
    have : ((m : ℂ) + n * τ) * a = m * a + n * (τ * a) := by ring
    rw [this]
    exact T.sub_mem ht (T.add_mem (int_mul_mem haT m) (int_mul_mem hτ n))
  have h2 := hmin _ hd (sub_ne_zero.mpr hne)
  have e : t - (m + n * τ) * a = (t / a - (m + n * τ)) * a := by
    field_simp
  rw [e, norm_mul] at h2
  rw [Complex.normSq_eq_norm_sq] at h
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have h0 := norm_nonneg (t / a - (m + n * τ))
  nlinarith

/-- A lattice stable under a reflection `t ↦ v * conj t` has a basis which is either
rectangular (`p` fixed, `q` negated) or rhombic (`p`, `q` swapped). -/
lemma exists_refl_basis {T : AddSubgroup ℂ} (hd : Discrete T) (hr : Rank2 T) {v : ℂ}
    (hv : ‖v‖ = 1) (hT : ∀ t ∈ T, v * conj t ∈ T) :
    ∃ p q : ℂ, p ∈ T ∧ q ∈ T ∧ (conj p * q).im ≠ 0 ∧
      (∀ t ∈ T, ∃ m n : ℤ, t = m * p + n * q) ∧
      ((v * conj p = p ∧ v * conj q = -q) ∨ v * conj p = q) := by
  have hvv : v * conj v = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]; simp
  let Fp : AddSubgroup ℂ :=
    { carrier := {t | t ∈ T ∧ v * conj t = t}
      zero_mem' := ⟨T.zero_mem, by simp⟩
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        exact ⟨T.add_mem ha hb, by rw [map_add, mul_add, ha', hb']⟩
      neg_mem' := by
        rintro a ⟨ha, ha'⟩
        exact ⟨T.neg_mem ha, by rw [map_neg, mul_neg, ha']⟩ }
  let Fm : AddSubgroup ℂ :=
    { carrier := {t | t ∈ T ∧ v * conj t = -t}
      zero_mem' := ⟨T.zero_mem, by simp⟩
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        exact ⟨T.add_mem ha hb, by rw [map_add, mul_add, ha', hb']; ring⟩
      neg_mem' := by
        rintro a ⟨ha, ha'⟩
        exact ⟨T.neg_mem ha, by rw [map_neg, mul_neg, ha']⟩ }
  have hdp : Discrete Fp := fun r => (hd r).subset (fun t ht => ⟨ht.1.1, ht.2⟩)
  have hdm : Discrete Fm := fun r => (hd r).subset (fun t ht => ⟨ht.1.1, ht.2⟩)
  have parP : ∀ x y : ℂ, v * conj x = x → v * conj y = y → (conj x * y).im = 0 := by
    intro x y hx hy
    apply Complex.conj_eq_iff_im.mp
    simp only [map_mul, conj_conj]
    linear_combination (-conj y) * hx + conj x * hy
  have parM : ∀ x y : ℂ, v * conj x = -x → v * conj y = -y → (conj x * y).im = 0 := by
    intro x y hx hy
    apply Complex.conj_eq_iff_im.mp
    simp only [map_mul, conj_conj]
    linear_combination (conj y) * hx - conj x * hy
  have fixP : ∀ t : ℂ, v * conj (t + v * conj t) = t + v * conj t := by
    intro t
    simp only [map_add, map_mul, conj_conj]
    linear_combination t * hvv
  have fixM : ∀ t : ℂ, v * conj (t - v * conj t) = -(t - v * conj t) := by
    intro t
    simp only [map_sub, map_mul, conj_conj]
    linear_combination (-t) * hvv
  obtain ⟨t1, t2, h1, h2, h12⟩ := hr
  have exP : ∃ r0, r0 ∈ Fp ∧ r0 ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have e1 := hcon _ ⟨T.add_mem h1 (hT _ h1), fixP t1⟩
    have e2 := hcon _ ⟨T.add_mem h2 (hT _ h2), fixP t2⟩
    exact h12 (parM t1 t2 (by linear_combination e1) (by linear_combination e2))
  have exM : ∃ s0, s0 ∈ Fm ∧ s0 ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have e1 := hcon _ ⟨T.sub_mem h1 (hT _ h1), fixM t1⟩
    have e2 := hcon _ ⟨T.sub_mem h2 (hT _ h2), fixM t2⟩
    exact h12 (parP t1 t2 (by linear_combination -e1) (by linear_combination -e2))
  obtain ⟨r0, hr0, hr0ne⟩ := exP
  obtain ⟨s0, hs0, hs0ne⟩ := exM
  obtain ⟨r, hrF, hrne, hrmin⟩ := exists_min hdp (fun t => t ≠ 0) hr0 hr0ne
  obtain ⟨s, hsF, hsne, hsmin⟩ := exists_min hdm (fun t => t ≠ 0) hs0 hs0ne
  have hrT : r ∈ T := hrF.1
  have hsT : s ∈ T := hsF.1
  have hr' : v * conj r = r := hrF.2
  have hs' : v * conj s = -s := hsF.2
  have hrs : (conj r * s).im ≠ 0 := by
    intro him
    have hz : conj (conj r * s) = -(conj r * s) := by
      simp only [map_mul, conj_conj]
      linear_combination (-conj s) * hr' + conj r * hs'
    have hre : (conj r * s).re = 0 := by
      have := congrArg Complex.re hz
      simp only [conj_re, neg_re] at this
      linarith
    have : conj r * s = 0 := Complex.ext hre him
    rcases mul_eq_zero.mp this with h | h
    · exact hrne (by simpa using h)
    · exact hsne h
  have key : ∀ t ∈ T, ∃ m n : ℤ, 2 * t = m * r + n * s := by
    intro t ht
    obtain ⟨m, hm⟩ := int_mul_of_shortest hrF hrne hrmin
      (show t + v * conj t ∈ Fp from ⟨T.add_mem ht (hT _ ht), fixP t⟩) (parP _ _ hr' (fixP t))
    obtain ⟨n, hn⟩ := int_mul_of_shortest hsF hsne hsmin
      (show t - v * conj t ∈ Fm from ⟨T.sub_mem ht (hT _ ht), fixM t⟩) (parM _ _ hs' (fixM t))
    exact ⟨m, n, by linear_combination hm + hn⟩
  have noEO : ∀ t ∈ T, ∀ j k : ℤ, 2 * t = (2 * j : ℂ) * r + (2 * k + 1 : ℂ) * s → False := by
    intro t ht j k h
    have hd' : t - (j : ℂ) * r - (k : ℂ) * s ∈ T :=
      T.sub_mem (T.sub_mem ht (int_mul_mem hrT j)) (int_mul_mem hsT k)
    have h2 : 2 * (t - (j : ℂ) * r - (k : ℂ) * s) = s := by linear_combination h
    have hF : t - (j : ℂ) * r - (k : ℂ) * s ∈ Fm := by
      refine ⟨hd', ?_⟩
      have : (2 : ℂ) * (v * conj (t - (j : ℂ) * r - (k : ℂ) * s))
          = 2 * (-(t - (j : ℂ) * r - (k : ℂ) * s)) := by
        have h3 := congrArg (fun z => v * conj z) h2
        simp only [map_mul, map_ofNat] at h3
        linear_combination h3 + hs' + h2
      exact mul_left_cancel₀ two_ne_zero this
    have hne : t - (j : ℂ) * r - (k : ℂ) * s ≠ 0 := by
      intro h0; rw [h0] at h2; exact hsne (by simpa using h2.symm)
    have hle := hsmin _ hF hne
    have hn2 : ‖s‖ = 2 * ‖t - (j : ℂ) * r - (k : ℂ) * s‖ := by
      conv_lhs => rw [← h2]
      rw [norm_mul]; simp
    have hpos : 0 < ‖t - (j : ℂ) * r - (k : ℂ) * s‖ := norm_pos_iff.mpr hne
    linarith
  have noOE : ∀ t ∈ T, ∀ j k : ℤ, 2 * t = (2 * j + 1 : ℂ) * r + (2 * k : ℂ) * s → False := by
    intro t ht j k h
    have hd' : t - (j : ℂ) * r - (k : ℂ) * s ∈ T :=
      T.sub_mem (T.sub_mem ht (int_mul_mem hrT j)) (int_mul_mem hsT k)
    have h2 : 2 * (t - (j : ℂ) * r - (k : ℂ) * s) = r := by linear_combination h
    have hF : t - (j : ℂ) * r - (k : ℂ) * s ∈ Fp := by
      refine ⟨hd', ?_⟩
      have : (2 : ℂ) * (v * conj (t - (j : ℂ) * r - (k : ℂ) * s))
          = 2 * (t - (j : ℂ) * r - (k : ℂ) * s) := by
        have h3 := congrArg (fun z => v * conj z) h2
        simp only [map_mul, map_ofNat] at h3
        linear_combination h3 + hr' - h2
      exact mul_left_cancel₀ two_ne_zero this
    have hne : t - (j : ℂ) * r - (k : ℂ) * s ≠ 0 := by
      intro h0; rw [h0] at h2; exact hrne (by simpa using h2.symm)
    have hle := hrmin _ hF hne
    have hn2 : ‖r‖ = 2 * ‖t - (j : ℂ) * r - (k : ℂ) * s‖ := by
      conv_lhs => rw [← h2]
      rw [norm_mul]; simp
    have hpos : 0 < ‖t - (j : ℂ) * r - (k : ℂ) * s‖ := norm_pos_iff.mpr hne
    linarith
  by_cases hA : ∃ t0 ∈ T, ∃ j k : ℤ, 2 * t0 = (2 * j + 1 : ℂ) * r + (2 * k + 1 : ℂ) * s
  · -- rhombic (centred) case
    obtain ⟨t0, ht0, j, k, h0⟩ := hA
    obtain ⟨p, hp⟩ : ∃ p : ℂ, p = t0 - (j : ℂ) * r - (k : ℂ) * s := ⟨_, rfl⟩
    have hpT : p ∈ T := by
      rw [hp]; exact T.sub_mem (T.sub_mem ht0 (int_mul_mem hrT j)) (int_mul_mem hsT k)
    have h2p : 2 * p = r + s := by rw [hp]; linear_combination h0
    have h2q : 2 * (v * conj p) = r - s := by
      have h3 := congrArg (fun z => v * conj z) h2p
      simp only [map_mul, map_ofNat, map_add] at h3
      linear_combination h3 + hr' + hs'
    refine ⟨p, v * conj p, hpT, hT _ hpT, ?_, ?_, Or.inr rfl⟩
    · intro him
      apply hrs
      have e : conj p * (v * conj p)
          = (((1 : ℝ) / 4 : ℝ) : ℂ) * ((conj r + conj s) * (r - s)) := by
        have h3 := congrArg conj h2p
        simp only [map_mul, map_ofNat, map_add] at h3
        push_cast
        linear_combination (1 / 4 : ℂ) * (2 * (v * conj p)) * h3 + (1 / 4 : ℂ) * (conj r + conj s) * h2q
      rw [e, Complex.im_ofReal_mul] at him
      have e2 : ((conj r + conj s) * (r - s)).im = -2 * (conj r * s).im := by
        simp only [mul_im, add_im, add_re, sub_im, sub_re, conj_re, conj_im]
        ring
      rw [e2] at him
      linarith
    · intro t ht
      obtain ⟨m, n, hmn⟩ := key t ht
      rcases Int.even_or_odd' m with ⟨j', rfl | rfl⟩ <;>
        rcases Int.even_or_odd' n with ⟨k', rfl | rfl⟩
      · refine ⟨j' + k', j' - k', ?_⟩
        push_cast at hmn ⊢
        apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
        linear_combination hmn - (j' + k' : ℂ) * h2p - (j' - k' : ℂ) * h2q
      · exact (noEO t ht j' k' (by push_cast at hmn ⊢; exact hmn)).elim
      · exact (noOE t ht j' k' (by push_cast at hmn ⊢; exact hmn)).elim
      · refine ⟨j' + k' + 1, j' - k', ?_⟩
        push_cast at hmn ⊢
        apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
        linear_combination hmn - (j' + k' + 1 : ℂ) * h2p - (j' - k' : ℂ) * h2q
  · -- rectangular case
    refine ⟨r, s, hrT, hsT, hrs, ?_, Or.inl ⟨hr', hs'⟩⟩
    intro t ht
    obtain ⟨m, n, hmn⟩ := key t ht
    rcases Int.even_or_odd' m with ⟨j', rfl | rfl⟩ <;>
      rcases Int.even_or_odd' n with ⟨k', rfl | rfl⟩
    · refine ⟨j', k', ?_⟩
      push_cast at hmn
      apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
      linear_combination hmn
    · exact (noEO t ht j' k' (by push_cast at hmn ⊢; exact hmn)).elim
    · exact (noOE t ht j' k' (by push_cast at hmn ⊢; exact hmn)).elim
    · exact (hA ⟨t, ht, j', k', by push_cast at hmn ⊢; exact hmn⟩).elim

end

end Submission.Lattice
