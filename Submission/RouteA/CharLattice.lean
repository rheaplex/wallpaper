import Mathlib
import ChallengeDeps

/-!
# The translation lattice of a crystallographic group is characteristic

For a crystallographic group `G ≤ E(d)` (in the sense of `WallpaperSpec.CrystallographicGroup`)
we define `translationSubgroup G`, the subgroup of elements of `G` whose linear part is the
identity, and prove:

* `mem_translationSubgroup_iff`: it consists exactly of the pure translations lying in `G`;
* it is normal (`translationSubgroup_normal`) and abelian (`translationSubgroup_comm`);
* `normal_abelian_le_translationSubgroup`: it contains every normal abelian subgroup of `G`;
* `translationSubgroup_unique`: it is the unique maximal normal abelian subgroup of `G`;
* `map_translationSubgroup`: every abstract group isomorphism between two crystallographic
  groups maps the translation subgroup onto the translation subgroup.

The key geometric input is that an orthogonal map `M` with `(M - 1)² w = 0` fixes `w`, applied
to a basis of translation vectors of `G`.
-/

namespace Submission.CharacteristicLattice

open WallpaperSpec

/-- Core orthogonal-nilpotency lemma: if `M` is a linear isometry of `ℝ^d`
    satisfying `(M - I)² x = 0`, then `M x = x`. -/
lemma linearIsometry_eq_self_of_sq_sub_eq_zero {d : ℕ}
    (M : Euc d ≃ₗᵢ[ℝ] Euc d) {x : Euc d}
    (hsq : M (M x - x) = M x - x) : M x = x := by
  set y : Euc d := M x - x
  have hMy : M y = y := hsq
  have hinner : @inner ℝ (Euc d) _ y y = 0 := by
    have h1 : @inner ℝ (Euc d) _ y (M x) = @inner ℝ (Euc d) _ y x := by
      calc @inner ℝ (Euc d) _ y (M x)
          = @inner ℝ (Euc d) _ (M y) (M x) := by rw [hMy]
        _ = @inner ℝ (Euc d) _ y x := M.inner_map_map y x
    calc @inner ℝ (Euc d) _ y y
        = @inner ℝ (Euc d) _ y (M x - x) := rfl
      _ = @inner ℝ (Euc d) _ y (M x) - @inner ℝ (Euc d) _ y x := inner_sub_right _ _ _
      _ = 0 := by rw [h1, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner)

/-- Conjugating a translation `translation w` by an affine isometry `g`
    yields `translation (g.linearIsometryEquiv w)`, so commuting `g` with
    `[g, translation w] = translation (M w - w)` forces `M (M w - w) = M w - w`. -/
lemma sq_sub_eq_zero_of_normal_abelian {d : ℕ} (G : CrystallographicGroup d)
    (N : Subgroup G.carrier) [N.Normal] (hAb : ∀ a b : N, a * b = b * a)
    {g : G.carrier} (hg : g ∈ N) {w : Euc d} (hw : translation w ∈ G.carrier) :
    g.1.linearIsometryEquiv (g.1.linearIsometryEquiv w - w) =
      g.1.linearIsometryEquiv w - w := by
  set M := g.1.linearIsometryEquiv with hM
  -- the commutator `g * t * g⁻¹ * t⁻¹` is the translation by `M w - w`
  have key : (g.1 * translation w * g.1⁻¹ * (translation w)⁻¹ : EucMotion d)
      = translation (M w - w) := by
    refine AffineIsometryEquiv.ext fun x => ?_
    have h := g.1.map_vadd (g.1.symm (x - w)) w
    simp only [vadd_eq_add, AffineIsometryEquiv.apply_symm_apply] at h
    simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, AffineIsometryEquiv.coe_inv,
      translation, AffineIsometryEquiv.coe_vaddConst, AffineIsometryEquiv.coe_vaddConst_symm,
      vadd_eq_add, vsub_eq_sub]
    rw [add_comm (g.1.symm (x - w)) w, h, hM]
    abel
  let t : G.carrier := ⟨translation w, hw⟩
  have hc : g * t * g⁻¹ * t⁻¹ ∈ N := by
    have h1 : t * g⁻¹ * t⁻¹ ∈ N := (inferInstance : N.Normal).conj_mem _ (N.inv_mem hg) t
    have h2 := N.mul_mem hg h1
    simpa [mul_assoc] using h2
  have hcomm := congrArg Subtype.val (hAb ⟨g, hg⟩ ⟨g * t * g⁻¹ * t⁻¹, hc⟩)
  have hcomm' : g.1 * translation (M w - w) = translation (M w - w) * g.1 := by
    rw [← key]
    exact congrArg Subtype.val hcomm
  have h0 := congrArg (fun f : EucMotion d => f 0) hcomm'
  have h1 := g.1.map_vadd 0 (M w - w)
  simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, translation,
    AffineIsometryEquiv.coe_vaddConst, vadd_eq_add, zero_add, add_zero] at h0 h1
  rw [h1] at h0
  have h2 : M (M w - w) + g.1 0 = (M w - w) + g.1 0 := by rw [h0, add_comm]
  exact add_right_cancel h2

/-- Every element of a normal abelian subgroup `N` of a crystallographic group `G`
    has trivial linear part. -/
theorem normal_abelian_le_translations {d : ℕ} (G : CrystallographicGroup d)
    (N : Subgroup G.carrier) [N.Normal] (hAb : ∀ a b : N, a * b = b * a) :
    ∀ g ∈ N, g.1.linearIsometryEquiv = LinearIsometryEquiv.refl ℝ (Euc d) := by
  intro g hg
  rcases G.fullRankTranslations with ⟨v, hInd, hvMem⟩
  refine LinearIsometryEquiv.ext fun x => ?_
  have hBasis : ∀ i : Fin d, g.1.linearIsometryEquiv (v i) = v i := fun i =>
    linearIsometry_eq_self_of_sq_sub_eq_zero g.1.linearIsometryEquiv
      (sq_sub_eq_zero_of_normal_abelian G N hAb hg (hvMem i))
  have hSpan : Submodule.span ℝ (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hInd, Fintype.card_fin, finrank_euclideanSpace_fin])
  have hx : x ∈ Submodule.span ℝ (Set.range v) := by rw [hSpan]; trivial
  show g.1.linearIsometryEquiv x = x
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hBasis i
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | smul r a _ ha => rw [map_smul, ha]

/-- An affine isometry `g` of `ℝ^d` satisfies `g x = L x + g 0`, where `L` is its linear part. -/
lemma apply_eq_linear_add {d : ℕ} (g : EucMotion d) (x : Euc d) :
    g x = g.linearIsometryEquiv x + g 0 := by
  have h := g.map_vadd 0 x
  simpa only [vadd_eq_add, add_zero] using h

/-- The linear part of an affine isometry `g` of `ℝ^d` is the identity iff `g` acts as
    `x ↦ x + g 0`. -/
lemma linearIsometryEquiv_eq_refl_iff {d : ℕ} (g : EucMotion d) :
    g.linearIsometryEquiv = LinearIsometryEquiv.refl ℝ (Euc d) ↔ ∀ x, g x = x + g 0 := by
  constructor
  · intro h x
    rw [apply_eq_linear_add g x, h]
    rfl
  · intro h
    refine LinearIsometryEquiv.ext fun x => ?_
    have h1 := apply_eq_linear_add g x
    rw [h x] at h1
    exact (add_right_cancel h1).symm

/-- The linear part of an affine isometry `g` of `ℝ^d` is the identity iff `g` is a
    pure translation. -/
lemma linearIsometryEquiv_eq_refl_iff_exists_translation {d : ℕ} (g : EucMotion d) :
    g.linearIsometryEquiv = LinearIsometryEquiv.refl ℝ (Euc d) ↔
      ∃ v : Euc d, g = translation v := by
  rw [linearIsometryEquiv_eq_refl_iff]
  constructor
  · intro h
    refine ⟨g 0, AffineIsometryEquiv.ext fun x => ?_⟩
    rw [h x]
    simp [translation]
  · rintro ⟨v, rfl⟩ x
    simp [translation]

/-- The translation subgroup of a crystallographic group `G`: the elements of `G` whose
    linear part is the identity. -/
def translationSubgroup {d : ℕ} (G : CrystallographicGroup d) : Subgroup G.carrier where
  carrier := {g | g.1.linearIsometryEquiv = LinearIsometryEquiv.refl ℝ (Euc d)}
  mul_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq, linearIsometryEquiv_eq_refl_iff] at ha hb ⊢
    intro x
    simp only [Subgroup.coe_mul, AffineIsometryEquiv.coe_mul, Function.comp_apply]
    rw [ha (b.1 x), ha (b.1 0), hb x]
    abel
  one_mem' := by
    rw [Set.mem_ofPred_eq, linearIsometryEquiv_eq_refl_iff]
    intro x
    simp
  inv_mem' := by
    intro a ha
    rw [Set.mem_ofPred_eq, linearIsometryEquiv_eq_refl_iff] at ha ⊢
    intro x
    simp only [Subgroup.coe_inv, AffineIsometryEquiv.coe_inv]
    apply a.1.injective
    have h0 := ha (a.1.symm 0)
    rw [AffineIsometryEquiv.apply_symm_apply] at h0
    rw [AffineIsometryEquiv.apply_symm_apply, ha, add_assoc, ← h0, add_zero]

/-- Membership in the translation subgroup: the linear part is the identity. -/
lemma mem_translationSubgroup {d : ℕ} {G : CrystallographicGroup d} {g : G.carrier} :
    g ∈ translationSubgroup G ↔
      g.1.linearIsometryEquiv = LinearIsometryEquiv.refl ℝ (Euc d) :=
  Iff.rfl

/-- The translation subgroup of `G` consists exactly of the pure translations lying in `G`. -/
theorem mem_translationSubgroup_iff {d : ℕ} {G : CrystallographicGroup d} {g : G.carrier} :
    g ∈ translationSubgroup G ↔ ∃ v : Euc d, g.1 = translation v :=
  linearIsometryEquiv_eq_refl_iff_exists_translation g.1

/-- The translation subgroup of a crystallographic group is normal. -/
instance translationSubgroup_normal {d : ℕ} (G : CrystallographicGroup d) :
    (translationSubgroup G).Normal where
  conj_mem := by
    intro n hn g
    rw [mem_translationSubgroup, linearIsometryEquiv_eq_refl_iff] at hn ⊢
    have key : ∀ x : Euc d, g.1 (n.1 (g.1.symm x)) = x + g.1.linearIsometryEquiv (n.1 0) := by
      intro x
      have h := g.1.map_vadd (g.1.symm x) (n.1 0)
      rw [vadd_eq_add, vadd_eq_add, AffineIsometryEquiv.apply_symm_apply] at h
      rw [hn (g.1.symm x), add_comm (g.1.symm x), h, add_comm]
    intro x
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, AffineIsometryEquiv.coe_mul,
      AffineIsometryEquiv.coe_inv, Function.comp_apply]
    rw [key x, key 0, zero_add]

/-- The translation subgroup of a crystallographic group is abelian. -/
theorem translationSubgroup_comm {d : ℕ} (G : CrystallographicGroup d) :
    ∀ a b : translationSubgroup G, a * b = b * a := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  rw [mem_translationSubgroup, linearIsometryEquiv_eq_refl_iff] at ha hb
  refine Subtype.ext (Subtype.ext (AffineIsometryEquiv.ext fun x => ?_))
  simp only [Subgroup.coe_mul, AffineIsometryEquiv.coe_mul, Function.comp_apply]
  rw [ha (b.1 x), hb x, hb (a.1 x), ha x]
  abel

/-- The translation subgroup contains every normal abelian subgroup of a crystallographic
    group. -/
theorem normal_abelian_le_translationSubgroup {d : ℕ} (G : CrystallographicGroup d)
    (N : Subgroup G.carrier) [N.Normal] (hAb : ∀ a b : N, a * b = b * a) :
    N ≤ translationSubgroup G :=
  fun g hg => normal_abelian_le_translations G N hAb g hg

/-- The translation subgroup is the unique maximal normal abelian subgroup: any normal
    abelian subgroup containing every normal abelian subgroup is equal to it. -/
theorem translationSubgroup_unique {d : ℕ} (G : CrystallographicGroup d)
    (Λ' : Subgroup G.carrier) [Λ'.Normal] (hAb : ∀ a b : Λ', a * b = b * a)
    (hmax : ∀ N : Subgroup G.carrier, N.Normal → (∀ a b : N, a * b = b * a) → N ≤ Λ') :
    Λ' = translationSubgroup G :=
  le_antisymm (normal_abelian_le_translationSubgroup G Λ' hAb)
    (hmax _ (translationSubgroup_normal G) (translationSubgroup_comm G))

/-- An abstract group isomorphism between crystallographic groups maps the translation
    subgroup into the translation subgroup. -/
theorem map_translationSubgroup_le {d : ℕ} (G₁ G₂ : CrystallographicGroup d)
    (e : G₁.carrier ≃* G₂.carrier) :
    (translationSubgroup G₁).map e.toMonoidHom ≤ translationSubgroup G₂ := by
  have : ((translationSubgroup G₁).map e.toMonoidHom).Normal :=
    (translationSubgroup_normal G₁).map e.toMonoidHom e.surjective
  refine normal_abelian_le_translationSubgroup G₂ _ ?_
  rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
  refine Subtype.ext ?_
  have h := congrArg Subtype.val (translationSubgroup_comm G₁ ⟨x, hx⟩ ⟨y, hy⟩)
  change e.toMonoidHom x * e.toMonoidHom y = e.toMonoidHom y * e.toMonoidHom x
  rw [← map_mul, ← map_mul]
  exact congrArg e.toMonoidHom h

/-- The translation lattice is characteristic: every abstract group isomorphism between
    crystallographic groups carries the translation subgroup onto the translation subgroup. -/
theorem map_translationSubgroup {d : ℕ} (G₁ G₂ : CrystallographicGroup d)
    (e : G₁.carrier ≃* G₂.carrier) :
    (translationSubgroup G₁).map e.toMonoidHom = translationSubgroup G₂ := by
  refine le_antisymm (map_translationSubgroup_le G₁ G₂ e) fun y hy => ?_
  refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
  exact map_translationSubgroup_le G₂ G₁ e.symm ⟨y, hy, rfl⟩

end Submission.CharacteristicLattice
