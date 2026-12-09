import Submission.RouteA.Catalog

/-!
# The signature table, proved for the models

`WallpaperCatalog.signature` records invariants of each wallpaper group.  This file defines
three of them for an arbitrary plane group `S` — the order of the point group `S / T`, the
existence of an element of order four in it, and the number of non-trivial cosets of the
translation subgroup that contain an involution — and proves that the standard models have
the tabulated values (`signature_values`).
-/

namespace Submission.WallpaperCatalog

open Complex ComplexConjugate Submission.Plane Submission.Lattice Polynomial

noncomputable section

/-- Linear part of a map: `f` with its value at the origin subtracted. -/
def lin (f : ℂ → ℂ) : ℂ → ℂ := fun z => f z - f 0

@[simp] lemma lin_rot (u b : ℂ) : lin (rot u b) = rot u 0 := by
  funext z; simp [lin]

@[simp] lemma lin_ref (u b : ℂ) : lin (ref u b) = ref u 0 := by
  funext z; simp [lin]

/-- Two elements of a plane group have the same linear part exactly when they differ by a
translation of the group, so `lin '' S` is the point group `S / T`. -/
lemma lin_eq_iff {S : Set (ℂ → ℂ)} (hS : IsPGroup S) {f g : ℂ → ℂ} (hf : f ∈ S) (hg : g ∈ S) :
    lin f = lin g ↔ ∃ t ∈ hS.T, f = rot 1 t ∘ g := by
  constructor
  · intro h
    obtain ⟨u, b, -, rfl | rfl⟩ := hS.form f hf <;> obtain ⟨u', b', -, rfl | rfl⟩ := hS.form g hg
    · rw [lin_rot, lin_rot] at h
      obtain ⟨rfl, -⟩ := rot_inj h
      exact ⟨b - b', hS.rot_sub_mem hg hf, by rw [rot_comp_rot]; exact rot_congr (by ring) (by ring)⟩
    · rw [lin_rot, lin_ref] at h
      exact absurd (rot_eq_ref h).1 (ne_zero_of_norm_one (hS.norm_of_rot hf))
    · rw [lin_rot, lin_ref] at h
      exact absurd (rot_eq_ref h.symm).1 (ne_zero_of_norm_one (hS.norm_of_rot hg))
    · rw [lin_ref, lin_ref] at h
      obtain ⟨rfl, -⟩ := ref_inj h
      exact ⟨b - b', hS.ref_sub_mem hg hf, by rw [rot_comp_ref]; exact ref_congr (by ring) (by ring)⟩
  · rintro ⟨t, -, rfl⟩
    funext z; simp [lin]

/-- The point group, as the set of linear parts. -/
def pointGroup (S : Set (ℂ → ℂ)) : Set (ℂ → ℂ) := lin '' S

/-- Order of the point group. -/
def pointOrder (S : Set (ℂ → ℂ)) : ℕ := (pointGroup S).ncard

/-- The point group has an element of order four. -/
def HasOrder4 (S : Set (ℂ → ℂ)) : Prop :=
  ∃ p ∈ pointGroup S, p ∘ p ≠ id ∧ p ∘ p ∘ p ∘ p = id

/-- Non-trivial cosets of the translation subgroup (indexed by their linear part) that
contain an involution. -/
def ord2Set (S : Set (ℂ → ℂ)) : Set (ℂ → ℂ) :=
  {p | p ∈ pointGroup S ∧ p ≠ id ∧ ∃ f ∈ S, lin f = p ∧ f ∘ f = id}

/-- Number of non-trivial cosets of the translation subgroup containing an involution. -/
def ord2Cosets (S : Set (ℂ → ℂ)) : ℕ := (ord2Set S).ncard

/-! ### Roots of unity -/

lemma roots_ncard {n : ℕ} (hn : 0 < n) : {u : ℂ | u ^ n = 1}.ncard = n := by
  have h : {u : ℂ | u ^ n = 1} = ↑(nthRootsFinset n (1 : ℂ)) := by
    ext u; simp [mem_nthRootsFinset hn]
  rw [h, Set.ncard_coe_finset]
  exact (Complex.isPrimitiveRoot_exp n hn.ne').card_nthRootsFinset

lemma rot0_inj : Function.Injective (fun u : ℂ => rot u 0) := fun _ _ h => (rot_inj h).1
lemma ref0_inj : Function.Injective (fun u : ℂ => ref u 0) := fun _ _ h => (ref_inj h).1

lemma roots_ne_zero {n : ℕ} (hn : 0 < n) {u : ℂ} (h : u ^ n = 1) : u ≠ 0 := by
  rintro rfl; rw [zero_pow hn.ne'] at h; exact zero_ne_one h

/-! ### Point groups of the models -/

/-- Linear parts of the reflections of a model. -/
def refParts (w : WG) : Set ℂ :=
  match w.r with
  | none => ∅
  | some (v, _) => (fun u => u * v) '' {u : ℂ | u ^ w.n = 1}

lemma refParts_ncard (w : WG) :
    (refParts w).ncard = if w.r = none then 0 else w.n := by
  unfold refParts
  rcases hr : w.r with _ | ⟨v, c⟩
  · simp
  · have hv : v ≠ 0 := ne_zero_of_norm_one (std_valid w v c hr).norm
    simp only [reduceCtorEq, ite_false]
    rw [Set.ncard_image_of_injective _ (mul_left_injective₀ hv), roots_ncard (std_base w).npos]

lemma refParts_finite (w : WG) : (refParts w).Finite := by
  unfold refParts
  rcases w.r with _ | ⟨v, c⟩
  · exact Set.finite_empty
  · exact (std_base w).roots_finite.image _

lemma mem_refParts {w : WG} {x : ℂ} : x ∈ refParts w ↔ ∃ d, ref x d ∈ std w := by
  unfold refParts
  rcases hr : w.r with _ | ⟨v, c⟩
  · simp only [Set.mem_empty_iff_false, false_iff]
    rintro ⟨d, h⟩; exact ref_not_mem_std hr h
  · constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u * c + 0, (ref_mem_std hr).mpr ⟨u, 0, hu, zero_mem _, rfl, rfl⟩⟩
    · rintro ⟨d, h⟩
      obtain ⟨u, b, hu, -, rfl, -⟩ := (ref_mem_std hr).mp h
      exact ⟨u, hu, rfl⟩

lemma pointGroup_std (w : WG) :
    pointGroup (std w) =
      (fun u : ℂ => rot u 0) '' {u : ℂ | u ^ w.n = 1} ∪ (fun x : ℂ => ref x 0) '' refParts w := by
  ext p
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨u, b, -, rfl | rfl⟩ := (std_isPGroup w).form f hf
    · exact Or.inl ⟨u, ((rot_mem_std w).mp hf).1, (lin_rot u b).symm⟩
    · exact Or.inr ⟨u, mem_refParts.mpr ⟨b, hf⟩, (lin_ref u b).symm⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨rot u 0, (rot_mem_std w).mpr ⟨hu, zero_mem _⟩, lin_rot u 0⟩
    · obtain ⟨d, hd⟩ := mem_refParts.mp hx
      exact ⟨ref x d, hd, lin_ref x d⟩

lemma rot_ref_disjoint (A B : Set ℂ) (hA : ∀ u ∈ A, u ≠ 0) :
    Disjoint ((fun u : ℂ => rot u 0) '' A) ((fun x : ℂ => ref x 0) '' B) := by
  rw [Set.disjoint_left]
  rintro p ⟨u, hu, rfl⟩ ⟨x, -, h⟩
  exact hA u hu (rot_eq_ref h.symm).1

theorem pointOrder_std (w : WG) :
    pointOrder (std w) = if w.r = none then w.n else 2 * w.n := by
  have hn := (std_base w).npos
  rw [pointOrder, pointGroup_std,
    Set.ncard_union_eq (rot_ref_disjoint _ _ fun u hu => roots_ne_zero hn hu)
      ((std_base w).roots_finite.image _) ((refParts_finite w).image _),
    Set.ncard_image_of_injective _ rot0_inj, Set.ncard_image_of_injective _ ref0_inj,
    roots_ncard hn, refParts_ncard]
  split_ifs <;> omega

/-! ### Elements of order four -/

theorem hasOrder4_std (w : WG) : HasOrder4 (std w) ↔ w.n = 4 := by
  constructor
  · rintro ⟨p, hp, h2, h4⟩
    rw [pointGroup_std] at hp
    rcases hp with ⟨u, hu, rfl⟩ | ⟨x, hx, rfl⟩
    · simp only [Set.mem_ofPred_eq] at hu
      have h4' : u ^ 4 = 1 := by
        have := congrFun h4 1
        simp only [Function.comp_apply, rot_apply, id] at this
        linear_combination this
      have h2' : u * u ≠ 1 := by
        intro h; apply h2
        funext z
        simp only [Function.comp_apply, rot_apply, id]
        linear_combination z * h
      rcases WG.n_cases w with h | h | h | h | h
      · rw [h, pow_one] at hu; subst hu; exact absurd (by ring) h2'
      · rw [h] at hu; exact absurd (by linear_combination hu) h2'
      · exact h
      · rw [h] at hu
        have : u = 1 := by linear_combination h4' - u * hu
        subst this; exact absurd (by ring) h2'
      · rw [h] at hu
        exact absurd (by linear_combination hu - u ^ 2 * h4') h2'
    · obtain ⟨d, hd⟩ := mem_refParts.mp hx
      have hn := (std_isPGroup w).norm_of_ref hd
      exfalso; apply h2
      rw [ref_comp_ref, mul_conj_of_norm_one hn, ← rot_one_zero]
      exact rot_congr rfl (by simp)
  · intro h
    refine ⟨rot I 0, ?_, ?_, ?_⟩
    · rw [pointGroup_std]
      exact Or.inl ⟨I, by simp only [Set.mem_ofPred_eq, h]; exact I_p4, rfl⟩
    · intro h'
      have := congrFun h' 1
      simp only [Function.comp_apply, rot_apply, id] at this
      have h2 : (-1 : ℂ) = 1 := by linear_combination this - I_sq
      norm_num at h2
    · funext z
      simp only [Function.comp_apply, rot_apply, id]
      linear_combination z * (I ^ 2 - 1) * I_sq

/-! ### Cosets containing an involution -/

lemma inv_rot (u b : ℂ) : rot u b ∘ rot u b = id ↔ u * u = 1 ∧ u * b + b = 0 := by
  rw [rot_comp_rot, ← rot_one_zero]
  exact ⟨rot_inj, fun ⟨h1, h2⟩ => rot_congr h1 h2⟩

lemma inv_ref {x : ℂ} (hx : ‖x‖ = 1) (d : ℂ) : ref x d ∘ ref x d = id ↔ x * conj d + d = 0 := by
  rw [ref_comp_ref, mul_conj_of_norm_one hx, ← rot_one_zero]
  exact ⟨fun h => (rot_inj h).2, fun h => rot_congr rfl h⟩

/-- Linear parts `x` of the reflections `z ↦ x * conj z + d` of `S` that are involutions
(true reflections rather than glides). -/
def invRef (S : Set (ℂ → ℂ)) : Set ℂ := {x | ∃ d, ref x d ∈ S ∧ x * conj d + d = 0}

/-- The half-turn coset, when the group contains a half-turn. -/
def halfSet (S : Set (ℂ → ℂ)) : Set (ℂ → ℂ) := {p | p = rot (-1) 0 ∧ ∃ b, rot (-1) b ∈ S}

lemma ord2Set_eq {S : Set (ℂ → ℂ)} (hS : IsPGroup S) :
    ord2Set S = halfSet S ∪ (fun x : ℂ => ref x 0) '' invRef S := by
  ext p
  constructor
  · rintro ⟨-, hne, f, hf, rfl, hff⟩
    obtain ⟨u, b, -, rfl | rfl⟩ := hS.form f hf
    · obtain ⟨h1, h2⟩ := (inv_rot u b).mp hff
      rcases pow_two_eq_one (by rw [pow_two]; exact h1) with rfl | rfl
      · have hb : b = 0 := by linear_combination (1 / 2 : ℂ) * h2
        subst hb
        exact absurd (by rw [lin_rot, rot_one_zero]) hne
      · exact Or.inl ⟨lin_rot _ _, b, hf⟩
    · exact Or.inr ⟨u, ⟨b, hf, (inv_ref (hS.norm_of_ref hf) b).mp hff⟩, (lin_ref u b).symm⟩
  · rintro (⟨rfl, b, hb⟩ | ⟨x, ⟨d, hd, hxd⟩, rfl⟩)
    · refine ⟨⟨rot (-1) b, hb, lin_rot _ _⟩, ?_, rot (-1) b, hb, lin_rot _ _,
        (inv_rot _ _).mpr ⟨by ring, by ring⟩⟩
      intro h
      have := congrFun h 1
      simp only [rot_apply, id] at this
      norm_num at this
    · refine ⟨⟨ref x d, hd, lin_ref _ _⟩, ?_, ref x d, hd, lin_ref _ _,
        (inv_ref (hS.norm_of_ref hd) d).mpr hxd⟩
      rw [← rot_one_zero]
      exact fun h => one_ne_zero (rot_eq_ref h.symm).1

lemma halfSet_one {S : Set (ℂ → ℂ)} (h : ∃ b, rot (-1) b ∈ S) : (halfSet S).ncard = 1 := by
  have : halfSet S = {rot (-1) 0} := by
    ext p; exact ⟨fun hp => hp.1, fun hp => ⟨hp, h⟩⟩
  rw [this, Set.ncard_singleton]

lemma halfSet_zero {S : Set (ℂ → ℂ)} (h : ¬∃ b, rot (-1) b ∈ S) : (halfSet S).ncard = 0 := by
  have : halfSet S = ∅ := by
    ext p; exact ⟨fun hp => h hp.2, fun hp => hp.elim⟩
  rw [this, Set.ncard_empty]

lemma ord2Cosets_eq {S : Set (ℂ → ℂ)} (hS : IsPGroup S) (hfin : (invRef S).Finite) :
    ord2Cosets S = (halfSet S).ncard + (invRef S).ncard := by
  rw [ord2Cosets, ord2Set_eq hS, Set.ncard_union_eq _ _ (hfin.image _),
    Set.ncard_image_of_injective _ ref0_inj]
  · rw [Set.disjoint_left]
    rintro p ⟨rfl, -⟩ ⟨x, -, h⟩
    have := (rot_eq_ref h.symm).1
    norm_num at this
  · exact (Set.finite_singleton (rot (-1) 0)).subset fun p hp => hp.1

lemma invRef_sub (w : WG) : invRef (std w) ⊆ refParts w :=
  fun _ ⟨d, hd, _⟩ => mem_refParts.mpr ⟨d, hd⟩

lemma half_std (w : WG) : (∃ b, rot (-1) b ∈ std w) ↔ (-1 : ℂ) ^ w.n = 1 :=
  ⟨fun ⟨_, h⟩ => ((rot_mem_std w).mp h).1, fun h => ⟨0, (rot_mem_std w).mpr ⟨h, zero_mem _⟩⟩⟩

theorem ord2Cosets_std (w : WG) :
    ord2Cosets (std w) = (halfSet (std w)).ncard + (invRef (std w)).ncard :=
  ord2Cosets_eq (std_isPGroup w) ((refParts_finite w).subset (invRef_sub w))

lemma invRef_none {w : WG} (hr : w.r = none) : (invRef (std w)).ncard = 0 := by
  have : invRef (std w) = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨d, hd, -⟩
    exact ref_not_mem_std hr hd
  rw [this, Set.ncard_empty]

/-- With a true mirror through the origin, every reflection coset contains a mirror. -/
lemma invRef_mirror {w : WG} {v : ℂ} (hr : w.r = some (v, 0)) :
    (invRef (std w)).ncard = w.n := by
  have : invRef (std w) = refParts w := by
    apply Set.Subset.antisymm (invRef_sub w)
    intro x hx
    simp only [refParts, hr] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    exact ⟨0, (ref_mem_std hr).mpr ⟨u, 0, hu, zero_mem _, rfl, by ring⟩, by simp⟩
  rw [this, refParts_ncard, hr]
  simp

/-! Glide models: which reflection cosets contain a true mirror. -/

lemma no_re {d : ℂ} {m : ℤ} (hd : d.re = 1 / 2 + m) : (1 : ℂ) * conj d + d ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  simp only [one_mul, add_re, conj_re, zero_re] at h1
  have h2 : ((2 * m + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
  have h3 : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast h2
  omega

lemma no_im {d : ℂ} {k : ℤ} (hd : d.im = -1 / 2 + k) : (-1 : ℂ) * conj d + d ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  simp only [neg_mul, one_mul, add_im, neg_im, conj_im, neg_neg, zero_im] at h1
  have h2 : ((2 * k - 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
  have h3 : (2 * k - 1 : ℤ) = 0 := by exact_mod_cast h2
  omega

lemma invRef_pg : (invRef (std .pg)).ncard = 0 := by
  have : invRef (std .pg) = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨d, hd, hxd⟩
    obtain ⟨u, b, hu, ⟨m, k, rfl⟩, rfl, rfl⟩ :=
      (ref_mem_std (w := .pg) (v := 1) (c := 1 / 2) rfl).mp hd
    change u ^ 1 = 1 at hu
    rw [pow_one] at hu; subst hu
    exact no_re (d := 1 * (1 / 2) + (m + k * I)) (m := m) (by simp) (by linear_combination hxd)
  rw [this, Set.ncard_empty]

lemma invRef_pmg : (invRef (std .pmg)).ncard = 1 := by
  have : invRef (std .pmg) = {-1} := by
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨d, hd, hxd⟩
      obtain ⟨u, b, hu, ⟨m, k, rfl⟩, rfl, rfl⟩ :=
        (ref_mem_std (w := .pmg) (v := 1) (c := 1 / 2) rfl).mp hd
      change u ^ 2 = 1 at hu
      rcases pow_two_eq_one hu with rfl | rfl
      · exact absurd (by linear_combination hxd)
          (no_re (d := 1 * (1 / 2) + (m + k * I)) (m := m) (by simp))
      · ring
    · rintro rfl
      refine ⟨-(1 / 2), (ref_mem_std (w := .pmg) (v := 1) (c := 1 / 2) rfl).mpr
        ⟨-1, 0, neg1_sq, zero_mem _, by ring, by ring⟩, ?_⟩
      rw [map_neg, conj_half]; ring
  rw [this, Set.ncard_singleton]

lemma invRef_pgg : (invRef (std .pgg)).ncard = 0 := by
  have : invRef (std .pgg) = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨d, hd, hxd⟩
    obtain ⟨u, b, hu, ⟨m, k, rfl⟩, rfl, rfl⟩ :=
      (ref_mem_std (w := .pgg) (v := 1) (c := (1 + I) / 2) rfl).mp hd
    change u ^ 2 = 1 at hu
    rcases pow_two_eq_one hu with rfl | rfl
    · exact no_re (d := 1 * ((1 + I) / 2) + (m + k * I)) (m := m) (by simp)
        (by linear_combination hxd)
    · exact no_im (d := -1 * ((1 + I) / 2) + (m + k * I)) (k := k) (by simp; ring)
        (by linear_combination hxd)
  rw [this, Set.ncard_empty]

lemma invRef_p4g : (invRef (std .p4g)).ncard = 2 := by
  have : invRef (std .p4g) = {I, -I} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨d, hd, hxd⟩
      obtain ⟨u, b, hu, ⟨m, k, rfl⟩, rfl, rfl⟩ :=
        (ref_mem_std (w := .p4g) (v := 1) (c := (1 + I) / 2) rfl).mp hd
      change u ^ 4 = 1 at hu
      rcases pow_four_eq_one hu with rfl | rfl | rfl | rfl
      · exact absurd (by linear_combination hxd)
          (no_re (d := 1 * ((1 + I) / 2) + (m + k * I)) (m := m) (by simp))
      · exact absurd (by linear_combination hxd)
          (no_im (d := -1 * ((1 + I) / 2) + (m + k * I)) (k := k) (by simp; ring))
      · left; ring
      · right; ring
    · rintro (rfl | rfl)
      · refine ⟨I * ((1 + I) / 2) + 0, (ref_mem_std (w := .p4g) (v := 1) (c := (1 + I) / 2) rfl).mpr
          ⟨I, 0, I_p4, zero_mem _, by ring, rfl⟩, ?_⟩
        simp only [map_add, map_mul, conj_I, conj_hI, map_zero]
        linear_combination (I / 2) * I_sq
      · refine ⟨-I * ((1 + I) / 2) + I, (ref_mem_std (w := .p4g) (v := 1) (c := (1 + I) / 2) rfl).mpr
          ⟨-I, I, show (-I : ℂ) ^ 4 = 1 by linear_combination (I ^ 2 - 1) * I_sq, ⟨0, 1, by simp⟩, by ring, rfl⟩, ?_⟩
        simp only [map_add, map_mul, map_neg, conj_I, conj_hI]
        linear_combination (I / 2) * I_sq
  rw [this, Set.ncard_pair]
  intro h
  have := congrArg Complex.im h
  simp at this
  norm_num at this

/-! ### The table -/

/-- **The tabulated signature values are the invariants of the models**: for every catalog
entry, the point-group order, the order-four flag and the number of involution cosets recorded
in `signature` are the values of `pointOrder`, `HasOrder4` and `ord2Cosets` on the standard
model.  (The two abelianization fields of `signature` are not covered here.) -/
theorem signature_values (i : WallpaperId) :
    pointOrder (std (toWG i)) = (signature i).pointGroupOrder ∧
    (HasOrder4 (std (toWG i)) ↔ (signature i).pointGroupHasOrder4 = true) ∧
    ord2Cosets (std (toWG i)) = (signature i).ord2Cosets := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pointOrder_std]; cases i <;> simp [toWG, WG.r, WG.n, signature]
  · rw [hasOrder4_std]; cases i <;> simp [toWG, WG.n, signature]
  · rw [ord2Cosets_std]
    cases i
    case p1 =>
      rw [show (halfSet (std (toWG .p1))).ncard = _ from halfSet_zero (fun h => absurd ((half_std _).mp h) (show (-1 : ℂ) ^ 1 ≠ 1 by norm_num)),
        show (invRef (std (toWG .p1))).ncard = _ from invRef_none (w := toWG .p1) rfl]
      rfl
    case p2 =>
      rw [show (halfSet (std (toWG .p2))).ncard = _ from halfSet_one ((half_std _).mpr (show (-1 : ℂ) ^ 2 = 1 by norm_num)),
        show (invRef (std (toWG .p2))).ncard = _ from invRef_none (w := toWG .p2) rfl]
      rfl
    case pm =>
      rw [show (halfSet (std (toWG .pm))).ncard = _ from halfSet_zero (fun h => absurd ((half_std _).mp h) (show (-1 : ℂ) ^ 1 ≠ 1 by norm_num)),
        show (invRef (std (toWG .pm))).ncard = _ from invRef_mirror (w := toWG .pm) rfl]
      rfl
    case pg =>
      rw [show (halfSet (std (toWG .pg))).ncard = _ from halfSet_zero (fun h => absurd ((half_std _).mp h) (show (-1 : ℂ) ^ 1 ≠ 1 by norm_num)),
        show (invRef (std (toWG .pg))).ncard = _ from invRef_pg]
      rfl
    case cm =>
      rw [show (halfSet (std (toWG .cm))).ncard = _ from halfSet_zero (fun h => absurd ((half_std _).mp h) (show (-1 : ℂ) ^ 1 ≠ 1 by norm_num)),
        show (invRef (std (toWG .cm))).ncard = _ from invRef_mirror (w := toWG .cm) rfl]
      rfl
    case pmm =>
      rw [show (halfSet (std (toWG .pmm))).ncard = _ from halfSet_one ((half_std _).mpr (show (-1 : ℂ) ^ 2 = 1 by norm_num)),
        show (invRef (std (toWG .pmm))).ncard = _ from invRef_mirror (w := toWG .pmm) rfl]
      rfl
    case pmg =>
      rw [show (halfSet (std (toWG .pmg))).ncard = _ from halfSet_one ((half_std _).mpr (show (-1 : ℂ) ^ 2 = 1 by norm_num)),
        show (invRef (std (toWG .pmg))).ncard = _ from invRef_pmg]
      rfl
    case pgg =>
      rw [show (halfSet (std (toWG .pgg))).ncard = _ from halfSet_one ((half_std _).mpr (show (-1 : ℂ) ^ 2 = 1 by norm_num)),
        show (invRef (std (toWG .pgg))).ncard = _ from invRef_pgg]
      rfl
    case cmm =>
      rw [show (halfSet (std (toWG .cmm))).ncard = _ from halfSet_one ((half_std _).mpr (show (-1 : ℂ) ^ 2 = 1 by norm_num)),
        show (invRef (std (toWG .cmm))).ncard = _ from invRef_mirror (w := toWG .cmm) rfl]
      rfl
    case p4 =>
      rw [show (halfSet (std (toWG .p4))).ncard = _ from halfSet_one ((half_std _).mpr (show (-1 : ℂ) ^ 4 = 1 by norm_num)),
        show (invRef (std (toWG .p4))).ncard = _ from invRef_none (w := toWG .p4) rfl]
      rfl
    case p4m =>
      rw [show (halfSet (std (toWG .p4m))).ncard = _ from halfSet_one ((half_std _).mpr (show (-1 : ℂ) ^ 4 = 1 by norm_num)),
        show (invRef (std (toWG .p4m))).ncard = _ from invRef_mirror (w := toWG .p4m) rfl]
      rfl
    case p4g =>
      rw [show (halfSet (std (toWG .p4g))).ncard = _ from halfSet_one ((half_std _).mpr (show (-1 : ℂ) ^ 4 = 1 by norm_num)),
        show (invRef (std (toWG .p4g))).ncard = _ from invRef_p4g]
      rfl
    case p3 =>
      rw [show (halfSet (std (toWG .p3))).ncard = _ from halfSet_zero (fun h => absurd ((half_std _).mp h) (show (-1 : ℂ) ^ 3 ≠ 1 by norm_num)),
        show (invRef (std (toWG .p3))).ncard = _ from invRef_none (w := toWG .p3) rfl]
      rfl
    case p3m1 =>
      rw [show (halfSet (std (toWG .p3m1))).ncard = _ from halfSet_zero (fun h => absurd ((half_std _).mp h) (show (-1 : ℂ) ^ 3 ≠ 1 by norm_num)),
        show (invRef (std (toWG .p3m1))).ncard = _ from invRef_mirror (w := toWG .p3m1) rfl]
      rfl
    case p31m =>
      rw [show (halfSet (std (toWG .p31m))).ncard = _ from halfSet_zero (fun h => absurd ((half_std _).mp h) (show (-1 : ℂ) ^ 3 ≠ 1 by norm_num)),
        show (invRef (std (toWG .p31m))).ncard = _ from invRef_mirror (w := toWG .p31m) rfl]
      rfl
    case p6 =>
      rw [show (halfSet (std (toWG .p6))).ncard = _ from halfSet_one ((half_std _).mpr (show (-1 : ℂ) ^ 6 = 1 by norm_num)),
        show (invRef (std (toWG .p6))).ncard = _ from invRef_none (w := toWG .p6) rfl]
      rfl
    case p6m =>
      rw [show (halfSet (std (toWG .p6m))).ncard = _ from halfSet_one ((half_std _).mpr (show (-1 : ℂ) ^ 6 = 1 by norm_num)),
        show (invRef (std (toWG .p6m))).ncard = _ from invRef_mirror (w := toWG .p6m) rfl]
      rfl

end

end Submission.WallpaperCatalog
