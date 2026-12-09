-- ChallengeDeps.lean (READ-ONLY TRUSTED SPECIFICATION)
import Mathlib

namespace WallpaperSpec

/-- `d`-dimensional Euclidean space `ℝ^d` with standard L2 inner product. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The Euclidean motion group `E(d)` of affine isometries of `ℝ^d`. -/
abbrev EucMotion (d : ℕ) := Euc d ≃ᵃⁱ[ℝ] Euc d

/-- Pure translation by vector `v : ℝ^d` as an element of `E(d)`. -/
noncomputable def translation {d : ℕ} (v : Euc d) : EucMotion d :=
  AffineIsometryEquiv.vaddConst ℝ v

/-- Discreteness encoded via proper discontinuity on `ℝ^d`: for every point `x`
    and radius `r`, only finitely many group elements keep `x` within the
    closed ball of radius `r`. Avoids putting a topology on `EucMotion d`. -/
def IsProperlyDiscontinuous {d : ℕ} (G : Subgroup (EucMotion d)) : Prop :=
  ∀ (x : Euc d) (r : ℝ), { g : G | dist (g.1 x) x ≤ r }.Finite

/-- Cocompactness encoded via existence of `d` linearly independent translations in `G`. -/
def HasFullRankTranslations {d : ℕ} (G : Subgroup (EucMotion d)) : Prop :=
  ∃ v : Fin d → Euc d,
    LinearIndependent ℝ v ∧ ∀ i : Fin d, translation (v i) ∈ G

/-- A `d`-dimensional crystallographic group: a properly discontinuous subgroup
    of `E(d)` containing `d` linearly independent translations. -/
structure CrystallographicGroup (d : ℕ) where
  carrier : Subgroup (EucMotion d)
  properlyDiscontinuous : IsProperlyDiscontinuous carrier
  fullRankTranslations : HasFullRankTranslations carrier

/-- Two crystallographic groups are affinely equivalent if their images in
    `Aff(ℝ^d)` are conjugate by some invertible affine transformation `φ : ℝ^d ≃ᵃ[ℝ] ℝ^d`. -/
def AffinelyEquivalent {d : ℕ} (G₁ G₂ : CrystallographicGroup d) : Prop :=
  ∃ φ : Euc d ≃ᵃ[ℝ] Euc d,
    (∀ g ∈ G₁.carrier, ∃ h ∈ G₂.carrier,
      φ.trans (h.toAffineEquiv.trans φ.symm) = g.toAffineEquiv) ∧
    (∀ h ∈ G₂.carrier, ∃ g ∈ G₁.carrier,
      φ.trans (h.toAffineEquiv.trans φ.symm) = g.toAffineEquiv)

theorem affinelyEquivalent_equivalence (d : ℕ) :
    Equivalence (@AffinelyEquivalent d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G
    exact ⟨AffineEquiv.refl ℝ (Euc d),
      fun g hg => ⟨g, hg, AffineEquiv.ext fun _ => rfl⟩,
      fun h hh => ⟨h, hh, AffineEquiv.ext fun _ => rfl⟩⟩
  · intro G₁ G₂ ⟨φ, h12, h21⟩
    refine ⟨φ.symm, ?_, ?_⟩
    · intro h hh
      rcases h21 h hh with ⟨g, hg, hEq⟩
      refine ⟨g, hg, AffineEquiv.ext fun x => ?_⟩
      have e := congrArg (fun f : Euc d ≃ᵃ[ℝ] Euc d => φ (f (φ.symm x))) hEq
      simp only [AffineEquiv.trans_apply, AffineEquiv.apply_symm_apply] at e
      exact e.symm
    · intro g hg
      rcases h12 g hg with ⟨h, hh, hEq⟩
      refine ⟨h, hh, AffineEquiv.ext fun x => ?_⟩
      have e := congrArg (fun f : Euc d ≃ᵃ[ℝ] Euc d => φ (f (φ.symm x))) hEq
      simp only [AffineEquiv.trans_apply, AffineEquiv.apply_symm_apply] at e
      exact e.symm
  · intro G₁ G₂ G₃ ⟨φ, h12, h21⟩ ⟨ψ, h23, h32⟩
    refine ⟨φ.trans ψ, ?_, ?_⟩
    · intro g hg
      rcases h12 g hg with ⟨h, hh, hEq1⟩
      rcases h23 h hh with ⟨k, hk, hEq2⟩
      refine ⟨k, hk, AffineEquiv.ext fun x => ?_⟩
      have e1 := congrArg (fun f : Euc d ≃ᵃ[ℝ] Euc d => f x) hEq1
      have e2 := congrArg (fun f : Euc d ≃ᵃ[ℝ] Euc d => φ.symm (f (φ x))) hEq2
      simp only [AffineEquiv.trans_apply] at e1 e2
      exact e2.trans e1
    · intro k hk
      rcases h32 k hk with ⟨h, hh, hEq2⟩
      rcases h21 h hh with ⟨g, hg, hEq1⟩
      refine ⟨g, hg, AffineEquiv.ext fun x => ?_⟩
      have e1 := congrArg (fun f : Euc d ≃ᵃ[ℝ] Euc d => f x) hEq1
      have e2 := congrArg (fun f : Euc d ≃ᵃ[ℝ] Euc d => φ.symm (f (φ x))) hEq2
      simp only [AffineEquiv.trans_apply] at e1 e2
      exact e2.trans e1

def crystallographicSetoid (d : ℕ) : Setoid (CrystallographicGroup d) where
  r := AffinelyEquivalent
  iseqv := affinelyEquivalent_equivalence d

/-- The cardinality of affine equivalence classes of `d`-dimensional
    crystallographic groups (`0` if infinite, via `Nat.card`). -/
noncomputable def crystallographicCount (d : ℕ) : ℕ :=
  Nat.card (Quotient (crystallographicSetoid d))

end WallpaperSpec