import Cloud.Route.Crop.AppliedLinksPart0348Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0348Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((348,26,1,0),P348L26S1O0.box),((348,26,2,0),P348L26S2O0.box),((348,26,3,0),P348L26S3O0.box),((348,26,4,0),P348L26S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP348L26S1O0 : source (348,26,1,0) = some P348L26S1O0.box := by decide +kernel
theorem sourceP348L26S2O0 : source (348,26,2,0) = some P348L26S2O0.box := by decide +kernel
theorem sourceP348L26S3O0 : source (348,26,3,0) = some P348L26S3O0.box := by decide +kernel
theorem sourceP348L26S4O0 : source (348,26,4,0) = some P348L26S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (348,26,1,0) ∨ k = (348,26,2,0) ∨ k = (348,26,3,0) ∨ k = (348,26,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0348.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3
  · subst k
    have same : P348L26S1O0.box = b := Option.some.inj (sourceP348L26S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0348Block0000.rowP348L26S1O0 p w inside
  · subst k
    have same : P348L26S2O0.box = b := Option.some.inj (sourceP348L26S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0348Block0000.rowP348L26S2O0 p w inside
  · subst k
    have same : P348L26S3O0.box = b := Option.some.inj (sourceP348L26S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0348Block0000.rowP348L26S3O0 p w inside
  · subst k
    have same : P348L26S4O0.box = b := Option.some.inj (sourceP348L26S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0348Block0000.rowP348L26S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0348Block0000
