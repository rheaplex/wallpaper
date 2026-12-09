import Submission.RouteA.Signature
import Submission.RouteA.AbelData

/-!
# The signature table is the table of invariants of the models

Combines `signature_values` (point-group order, order-four flag, involution cosets) and
`abelianization` (free rank and torsion of the abelianization).
-/

namespace Submission.WallpaperCatalog

open Submission.Plane

/-- **Every field of the signature table is proved.**  For each catalog entry `i`, with
`S = Plane.std (toWG i)` the model that the classification theorem uses:

* `pointGroupOrder` is the number of linear parts of `S` (the order of `S / T`);
* `pointGroupHasOrder4` records whether some linear part has order four;
* `ord2Cosets` is the number of non-trivial cosets of the translation subgroup containing an
  involution;
* `abelFreeRank` and `abelTorsion` describe the abelianization: `S` maps onto
  `ℤ ^ abelFreeRank × ∏ ZMod (abelTorsion)ᵢ` with kernel inside the commutator subgroup. -/
theorem signature_table (i : WallpaperId) :
    pointOrder (std (toWG i)) = (signature i).pointGroupOrder ∧
    (HasOrder4 (std (toWG i)) ↔ (signature i).pointGroupHasOrder4 = true) ∧
    ord2Cosets (std (toWG i)) = (signature i).ord2Cosets ∧
    AbelIs (std (toWG i)) (SigGroup (signature i)) :=
  ⟨(signature_values i).1, (signature_values i).2.1, (signature_values i).2.2, abelianization i⟩

end Submission.WallpaperCatalog
