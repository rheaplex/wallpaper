import Submission.Distinct
import ChallengeDeps

/-!
# Transfer between `EuclideanSpace ℝ (Fin 2)` and `ℂ`, and the final count
-/

namespace Submission.Transfer

open Complex ComplexConjugate WallpaperSpec Submission.Plane

noncomputable section

/-- The standard isometry `ℝ² ≃ ℂ`. -/
def ι : Euc 2 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- A Euclidean motion, read as a self-map of `ℂ`. -/
def cx (g : EucMotion 2) : ℂ → ℂ := fun z => ι (g (ι.symm z))

lemma cx_injective : Function.Injective cx := by
  intro g g' h
  refine AffineIsometryEquiv.ext fun x => ?_
  have := congrFun h (ι x)
  simp only [cx, LinearIsometryEquiv.symm_apply_apply] at this
  exact ι.injective this

lemma cx_one : cx 1 = id := by
  funext z; simp [cx]

lemma cx_mul (g g' : EucMotion 2) : cx (g * g') = cx g ∘ cx g' := by
  funext z; simp [cx, AffineIsometryEquiv.coe_mul]

lemma cx_translation (v : Euc 2) : cx (translation v) = rot 1 (ι v) := by
  funext z
  simp [cx, translation, AffineIsometryEquiv.coe_vaddConst]

lemma cx_zero (g : EucMotion 2) : ‖cx g 0‖ = dist (g 0) 0 := by
  simp [cx]

lemma cx_form (g : EucMotion 2) :
    ∃ u b : ℂ, ‖u‖ = 1 ∧ (cx g = rot u b ∨ cx g = ref u b) := by
  let L : ℂ ≃ₗᵢ[ℝ] ℂ := ι.symm.trans (g.linearIsometryEquiv.trans ι)
  have key : ∀ z, cx g z = L z + ι (g 0) := by
    intro z
    have h := g.map_vadd 0 (ι.symm z)
    simp only [vadd_eq_add, add_zero] at h
    simp only [cx]
    rw [h, map_add]
    rfl
  obtain ⟨a, h | h⟩ := linear_isometry_complex L
  · refine ⟨a, ι (g 0), a.norm_coe, Or.inl (funext fun z => ?_)⟩
    rw [key, h, rotation_apply, rot_apply]
  · refine ⟨a, ι (g 0), a.norm_coe, Or.inr (funext fun z => ?_)⟩
    rw [key, h, ref_apply]
    simp [rotation_apply]

/-- Lift an affine isometry of `ℂ` to a Euclidean motion. -/
def lift (A : ℂ ≃ᵃⁱ[ℝ] ℂ) : EucMotion 2 :=
  ι.toAffineIsometryEquiv.trans (A.trans ι.symm.toAffineIsometryEquiv)

lemma cx_lift (A : ℂ ≃ᵃⁱ[ℝ] ℂ) : cx (lift A) = A := by
  funext z; simp [cx, lift]

lemma exists_rot {u : ℂ} (hu : ‖u‖ = 1) (b : ℂ) : ∃ g : EucMotion 2, cx g = rot u b := by
  let c : Circle := ⟨u, by simp [Submonoid.unitSphere, hu]⟩
  refine ⟨lift ((rotation c).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ ℂ b)), ?_⟩
  rw [cx_lift]
  funext z
  simp only [AffineIsometryEquiv.coe_trans, Function.comp_apply,
    LinearIsometryEquiv.coe_toAffineIsometryEquiv, AffineIsometryEquiv.coe_constVAdd,
    rotation_apply, vadd_eq_add, rot_apply]
  exact add_comm _ _

lemma exists_ref {u : ℂ} (hu : ‖u‖ = 1) (b : ℂ) : ∃ g : EucMotion 2, cx g = ref u b := by
  let c : Circle := ⟨u, by simp [Submonoid.unitSphere, hu]⟩
  refine ⟨lift ((conjLIE.trans (rotation c)).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ ℂ b)), ?_⟩
  rw [cx_lift]
  funext z
  simp only [AffineIsometryEquiv.coe_trans, Function.comp_apply,
    LinearIsometryEquiv.coe_toAffineIsometryEquiv, AffineIsometryEquiv.coe_constVAdd,
    LinearIsometryEquiv.trans_apply, conjLIE_apply, rotation_apply, vadd_eq_add, ref_apply]
  exact add_comm _ _

/-- The set of complex maps attached to a group of motions. -/
def toS (H : Subgroup (EucMotion 2)) : Set (ℂ → ℂ) := cx '' (H : Set (EucMotion 2))

lemma det_eq (a b : ℂ) : (conj a * b).im = a.re * b.im - a.im * b.re := by
  simp [mul_im]; ring

theorem toS_isPGroup (G : CrystallographicGroup 2) : IsPGroup (toS G.carrier) where
  form := by
    rintro f ⟨g, -, rfl⟩
    exact cx_form g
  one := ⟨1, G.carrier.one_mem, by rw [cx_one, rot_one_zero]⟩
  mul := by
    rintro f ⟨g, hg, rfl⟩ f' ⟨g', hg', rfl⟩
    exact ⟨g * g', G.carrier.mul_mem hg hg', cx_mul g g'⟩
  inv := by
    rintro f ⟨g, hg, rfl⟩
    exact ⟨cx g⁻¹, ⟨g⁻¹, G.carrier.inv_mem hg, rfl⟩, by
      rw [← cx_mul, mul_inv_cancel, cx_one]⟩
  pd := by
    intro r
    have hfin := G.properlyDiscontinuous 0 r
    refine (hfin.image (fun g : G.carrier => cx g.1)).subset ?_
    rintro f ⟨⟨g, hg, rfl⟩, hr⟩
    refine ⟨⟨g, hg⟩, ?_, rfl⟩
    rw [cx_zero] at hr
    exact hr
  rank := by
    obtain ⟨v, hv, hmem⟩ := G.fullRankTranslations
    refine ⟨ι (v 0), ι (v 1), ⟨_, hmem 0, cx_translation _⟩, ⟨_, hmem 1, cx_translation _⟩, ?_⟩
    intro h0
    rw [det_eq] at h0
    have hv' : LinearIndependent ℝ ![v 0, v 1] := by
      have e : v = ![v 0, v 1] := by
        funext i; fin_cases i <;> rfl
      rw [← e]; exact hv
    rw [LinearIndependent.pair_iff] at hv'
    have h1 := hv' (ι (v 1)).im (-(ι (v 0)).im) (ι.injective (by
      rw [map_add, map_smul, map_smul, map_zero]
      apply Complex.ext
      · simp; linarith
      · simp; ring))
    have h2 := hv' (ι (v 1)).re (-(ι (v 0)).re) (ι.injective (by
      rw [map_add, map_smul, map_smul, map_zero]
      apply Complex.ext
      · simp; ring
      · simp; linarith))
    have ha : ι (v 0) = 0 := by
      apply Complex.ext
      · simpa using h2.2
      · simpa using h1.2
    exact hv.ne_zero 0 (ι.injective (by rw [ha, map_zero]))

variable {S : Set (ℂ → ℂ)}

/-- The group of motions attached to a plane group of complex maps. -/
def ofS (hS : IsPGroup S) : CrystallographicGroup 2 where
  carrier :=
    { carrier := {g | cx g ∈ S}
      mul_mem' := by
        intro g g' hg hg'
        show cx (g * g') ∈ S
        rw [cx_mul]; exact hS.mul _ hg _ hg'
      one_mem' := by
        show cx 1 ∈ S
        rw [cx_one, ← rot_one_zero]; exact hS.one
      inv_mem' := by
        intro g hg
        show cx g⁻¹ ∈ S
        obtain ⟨h, hh, e⟩ := hS.inv _ hg
        have e2 : cx g⁻¹ ∘ cx g = id := by rw [← cx_mul, inv_mul_cancel, cx_one]
        have : h = cx g⁻¹ := by
          calc h = (cx g⁻¹ ∘ cx g) ∘ h := by rw [e2]; rfl
            _ = cx g⁻¹ ∘ (cx g ∘ h) := rfl
            _ = cx g⁻¹ := by rw [e]; rfl
        rwa [← this] }
  properlyDiscontinuous := by
    intro x r
    have hfin := hS.pd (r + 2 * ‖x‖)
    refine (hfin.preimage (f := fun g : {g : EucMotion 2 // cx g ∈ S} => cx g.1)
      (fun a _ b _ h => Subtype.ext (cx_injective h))).subset ?_
    intro g hg
    refine ⟨g.2, ?_⟩
    have hg' : dist (g.1 x) x ≤ r := hg
    show ‖cx g.1 0‖ ≤ r + 2 * ‖x‖
    rw [cx_zero]
    have h1 := dist_triangle4 (g.1 0) (g.1 x) x 0
    have h2 := g.1.dist_map 0 x
    rw [dist_zero_left] at h2
    have h3 : dist x 0 = ‖x‖ := dist_zero_right x
    linarith
  fullRankTranslations := by
    obtain ⟨a, b, ha, hb, hab⟩ := hS.rank
    rw [det_eq] at hab
    refine ⟨![ι.symm a, ι.symm b], ?_, ?_⟩
    · rw [LinearIndependent.pair_iff]
      intro s t h
      have h' := congrArg ι h
      simp only [map_add, map_smul, LinearIsometryEquiv.apply_symm_apply, map_zero] at h'
      have hre := congrArg Complex.re h'
      have him := congrArg Complex.im h'
      simp only [add_re, add_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul,
        sub_zero, add_zero, zero_re, zero_im] at hre him
      have hs : s * (a.re * b.im - a.im * b.re) = 0 := by
        linear_combination b.im * hre - b.re * him
      have ht : t * (a.re * b.im - a.im * b.re) = 0 := by
        linear_combination a.re * him - a.im * hre
      exact ⟨(mul_eq_zero.mp hs).resolve_right hab, (mul_eq_zero.mp ht).resolve_right hab⟩
    · intro i
      show cx (translation (![ι.symm a, ι.symm b] i)) ∈ S
      rw [cx_translation]
      fin_cases i
      · simpa using ha
      · simpa using hb

lemma toS_ofS (hS : IsPGroup S) : toS (ofS hS).carrier = S := by
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩; exact hg
  · intro hf
    obtain ⟨u, b, hu, rfl | rfl⟩ := hS.form f hf
    · obtain ⟨g, hg⟩ := exists_rot hu b
      exact ⟨g, by show cx g ∈ S; rw [hg]; exact hf, hg⟩
    · obtain ⟨g, hg⟩ := exists_ref hu b
      exact ⟨g, by show cx g ∈ S; rw [hg]; exact hf, hg⟩

/-- `ι` as an affine equivalence. -/
def ιA : Euc 2 ≃ᵃ[ℝ] ℂ := ι.toAffineIsometryEquiv.toAffineEquiv

@[simp] lemma ιA_apply (x : Euc 2) : ιA x = ι x := rfl
@[simp] lemma ιA_symm_apply (z : ℂ) : ιA.symm z = ι.symm z := rfl

theorem aff_iff (G₁ G₂ : CrystallographicGroup 2) :
    AffinelyEquivalent G₁ G₂ ↔ SEquiv (toS G₁.carrier) (toS G₂.carrier) := by
  constructor
  · rintro ⟨φ, h12, h21⟩
    have key : ∀ (g h : EucMotion 2),
        φ.trans (h.toAffineEquiv.trans φ.symm) = g.toAffineEquiv →
        ∀ z, (ιA.symm.trans (φ.trans ιA)) (cx g z) = cx h ((ιA.symm.trans (φ.trans ιA)) z) := by
      intro g h hEq z
      have e := congrArg (fun f : Euc 2 ≃ᵃ[ℝ] Euc 2 => φ (f (ι.symm z))) hEq
      simp only [AffineEquiv.trans_apply, AffineEquiv.apply_symm_apply,
        AffineIsometryEquiv.coe_toAffineEquiv] at e
      simp only [AffineEquiv.trans_apply, ιA_apply, ιA_symm_apply, cx,
        LinearIsometryEquiv.symm_apply_apply]
      rw [e]
    refine ⟨ιA.symm.trans (φ.trans ιA), ?_, ?_⟩
    · rintro f ⟨g, hg, rfl⟩
      obtain ⟨h, hh, hEq⟩ := h12 g hg
      exact ⟨cx h, ⟨h, hh, rfl⟩, key g h hEq⟩
    · rintro f ⟨h, hh, rfl⟩
      obtain ⟨g, hg, hEq⟩ := h21 h hh
      exact ⟨cx g, ⟨g, hg, rfl⟩, key g h hEq⟩
  · rintro ⟨ψ, h12, h21⟩
    have key : ∀ (g h : EucMotion 2), (∀ z, ψ (cx g z) = cx h (ψ z)) →
        (ιA.trans (ψ.trans ιA.symm)).trans
          (h.toAffineEquiv.trans (ιA.trans (ψ.trans ιA.symm)).symm) = g.toAffineEquiv := by
      intro g h hz
      refine AffineEquiv.ext fun x => ?_
      have e := hz (ι x)
      simp only [cx, LinearIsometryEquiv.symm_apply_apply] at e
      apply (ιA.trans (ψ.trans ιA.symm)).injective
      simp only [AffineEquiv.trans_apply, AffineIsometryEquiv.coe_toAffineEquiv, ιA_apply,
        ιA_symm_apply, AffineEquiv.apply_symm_apply]
      rw [e]
      simp
    refine ⟨ιA.trans (ψ.trans ιA.symm), ?_, ?_⟩
    · intro g hg
      obtain ⟨f, ⟨h, hh, rfl⟩, hz⟩ := h12 (cx g) ⟨g, hg, rfl⟩
      exact ⟨h, hh, key g h hz⟩
    · intro h hh
      obtain ⟨f, ⟨g, hg, rfl⟩, hz⟩ := h21 (cx h) ⟨h, hh, rfl⟩
      exact ⟨g, hg, key g h hz⟩

/-- The standard crystallographic group of each of the seventeen types. -/
def model (w : WG) : CrystallographicGroup 2 := ofS (std_isPGroup w)

/-- The class of each standard model. -/
def cls (w : WG) : Quotient (crystallographicSetoid 2) := Quotient.mk _ (model w)

theorem cls_injective : Function.Injective cls := by
  intro w w' h
  have h' : AffinelyEquivalent (model w) (model w') := Quotient.exact h
  rw [aff_iff, model, model, toS_ofS, toS_ofS] at h'
  exact std_inj h'

theorem cls_surjective : Function.Surjective cls := by
  intro q
  induction q using Quotient.inductionOn with
  | _ G =>
    obtain ⟨w, hw⟩ := classify (toS_isPGroup G)
    refine ⟨w, Quotient.sound ?_⟩
    show AffinelyEquivalent (model w) G
    rw [aff_iff, model, toS_ofS]
    exact hw.symm

theorem finite_classes : Finite (Quotient (crystallographicSetoid 2)) :=
  Finite.of_surjective cls cls_surjective

theorem count_eq : crystallographicCount 2 = 17 := by
  unfold crystallographicCount
  rw [← Nat.card_congr (Equiv.ofBijective cls ⟨cls_injective, cls_surjective⟩),
    Nat.card_eq_fintype_card, WG.card]

end

end Submission.Transfer
