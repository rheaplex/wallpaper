import Mathlib
import ChallengeDeps
import Submission.Transfer

/-!
# There are exactly 17 wallpaper groups

This file states the final theorem.  It is proved by the direct classification in
`Submission/Plane.lean` … `Submission/Transfer.lean`.

The Route A material (integer crystallographic restriction, Smith-normal-form certificates,
characteristic translation lattice, the catalog of generators and its signature table) is
**not** imported here.  It lives under `Submission/RouteA/` and is built separately with
`lake build Submission.RouteA` (`just routea`).
-/

open WallpaperSpec

namespace Submission

/-!
## Geometric-to-Algebraic Bridge & Target Theorem
The two bridge lemmas are discharged by the classification developed in `Submission/*.lean`
(identifying `ℝ²` with `ℂ`): `Plane.classify` shows every plane group is conjugate to one of
seventeen explicit models, `Plane.std_inj` shows those models are pairwise non-conjugate, and
`Transfer.count_eq` transports the count to `crystallographicCount 2`.
-/
namespace Bridge

/-- Upper bound and finiteness: every 2D crystallographic group is affinely equivalent to
    one of the seventeen standard models (`Transfer.cls_surjective`). -/
lemma finite_and_upper_bound_17 :
    Finite (Quotient (crystallographicSetoid 2)) ∧ crystallographicCount 2 ≤ 17 :=
  ⟨Transfer.finite_classes, Transfer.count_eq.le⟩

/-- Lower bound: the seventeen standard models are pairwise affinely inequivalent
    (`Transfer.cls_injective`). -/
lemma lower_bound_17 : 17 ≤ crystallographicCount 2 :=
  Transfer.count_eq.ge

end Bridge

/-- **There are exactly 17 wallpaper groups** (Fedorov 1891; Pólya–Niggli 1924). -/
theorem there_are_17_wallpaper_groups :
    crystallographicCount 2 = 17 :=
  le_antisymm Bridge.finite_and_upper_bound_17.2 Bridge.lower_bound_17

end Submission