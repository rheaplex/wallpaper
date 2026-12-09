import Mathlib
import ChallengeDeps

namespace Submission.Internal.CharacteristicLattice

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

/-- For any crystallographic group `G`, the pure translation subgroup `Λ` contains
    every normal abelian subgroup `N ◁ G`. Therefore `Λ` is characteristic in `G`. -/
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

end Submission.Internal.CharacteristicLattice