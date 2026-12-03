import Cloud.Route.Crop.AppliedLinksPart0449Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0449Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((449,59,1,0),P449L59S1O0.box),((449,59,5,0),P449L59S5O0.box),((449,83,0,0),P449L83S0O0.box),((449,83,1,0),P449L83S1O0.box),((449,83,2,0),P449L83S2O0.box),((449,83,3,0),P449L83S3O0.box),((449,83,4,0),P449L83S4O0.box),((449,83,5,0),P449L83S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP449L59S1O0 : source (449,59,1,0) = some P449L59S1O0.box := by decide +kernel
theorem sourceP449L59S5O0 : source (449,59,5,0) = some P449L59S5O0.box := by decide +kernel
theorem sourceP449L83S0O0 : source (449,83,0,0) = some P449L83S0O0.box := by decide +kernel
theorem sourceP449L83S1O0 : source (449,83,1,0) = some P449L83S1O0.box := by decide +kernel
theorem sourceP449L83S2O0 : source (449,83,2,0) = some P449L83S2O0.box := by decide +kernel
theorem sourceP449L83S3O0 : source (449,83,3,0) = some P449L83S3O0.box := by decide +kernel
theorem sourceP449L83S4O0 : source (449,83,4,0) = some P449L83S4O0.box := by decide +kernel
theorem sourceP449L83S5O0 : source (449,83,5,0) = some P449L83S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (449,59,1,0) ∨ k = (449,59,5,0) ∨ k = (449,83,0,0) ∨ k = (449,83,1,0) ∨ k = (449,83,2,0) ∨ k = (449,83,3,0) ∨ k = (449,83,4,0) ∨ k = (449,83,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0449.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · subst k
    have same : P449L59S1O0.box = b := Option.some.inj (sourceP449L59S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0449Block0000.rowP449L59S1O0 p w inside
  · subst k
    have same : P449L59S5O0.box = b := Option.some.inj (sourceP449L59S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0449Block0000.rowP449L59S5O0 p w inside
  · subst k
    have same : P449L83S0O0.box = b := Option.some.inj (sourceP449L83S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0449Block0000.rowP449L83S0O0 p w inside
  · subst k
    have same : P449L83S1O0.box = b := Option.some.inj (sourceP449L83S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0449Block0000.rowP449L83S1O0 p w inside
  · subst k
    have same : P449L83S2O0.box = b := Option.some.inj (sourceP449L83S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0449Block0000.rowP449L83S2O0 p w inside
  · subst k
    have same : P449L83S3O0.box = b := Option.some.inj (sourceP449L83S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0449Block0000.rowP449L83S3O0 p w inside
  · subst k
    have same : P449L83S4O0.box = b := Option.some.inj (sourceP449L83S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0449Block0000.rowP449L83S4O0 p w inside
  · subst k
    have same : P449L83S5O0.box = b := Option.some.inj (sourceP449L83S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0449Block0000.rowP449L83S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0449Block0000
