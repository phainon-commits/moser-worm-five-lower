import Cloud.Route.Crop.AppliedLinksPart0369Block0008
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,1406,1,0),P369L1406S1O0.box),((369,1406,2,0),P369L1406S2O0.box),((369,1406,4,0),P369L1406S4O0.box),((369,1406,8,0),P369L1406S8O0.box),((369,1427,2,0),P369L1427S2O0.box),((369,1427,3,0),P369L1427S3O0.box),((369,1427,4,0),P369L1427S4O0.box),((369,1427,6,0),P369L1427S6O0.box),((369,1427,8,0),P369L1427S8O0.box),((369,1427,9,0),P369L1427S9O0.box),((369,1427,10,0),P369L1427S10O0.box),((369,1427,11,0),P369L1427S11O0.box),((369,1427,13,0),P369L1427S13O0.box),((369,1430,0,0),P369L1430S0O0.box),((369,1430,1,0),P369L1430S1O0.box),((369,1430,2,0),P369L1430S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L1406S1O0 : source (369,1406,1,0) = some P369L1406S1O0.box := by decide +kernel
theorem sourceP369L1406S2O0 : source (369,1406,2,0) = some P369L1406S2O0.box := by decide +kernel
theorem sourceP369L1406S4O0 : source (369,1406,4,0) = some P369L1406S4O0.box := by decide +kernel
theorem sourceP369L1406S8O0 : source (369,1406,8,0) = some P369L1406S8O0.box := by decide +kernel
theorem sourceP369L1427S2O0 : source (369,1427,2,0) = some P369L1427S2O0.box := by decide +kernel
theorem sourceP369L1427S3O0 : source (369,1427,3,0) = some P369L1427S3O0.box := by decide +kernel
theorem sourceP369L1427S4O0 : source (369,1427,4,0) = some P369L1427S4O0.box := by decide +kernel
theorem sourceP369L1427S6O0 : source (369,1427,6,0) = some P369L1427S6O0.box := by decide +kernel
theorem sourceP369L1427S8O0 : source (369,1427,8,0) = some P369L1427S8O0.box := by decide +kernel
theorem sourceP369L1427S9O0 : source (369,1427,9,0) = some P369L1427S9O0.box := by decide +kernel
theorem sourceP369L1427S10O0 : source (369,1427,10,0) = some P369L1427S10O0.box := by decide +kernel
theorem sourceP369L1427S11O0 : source (369,1427,11,0) = some P369L1427S11O0.box := by decide +kernel
theorem sourceP369L1427S13O0 : source (369,1427,13,0) = some P369L1427S13O0.box := by decide +kernel
theorem sourceP369L1430S0O0 : source (369,1430,0,0) = some P369L1430S0O0.box := by decide +kernel
theorem sourceP369L1430S1O0 : source (369,1430,1,0) = some P369L1430S1O0.box := by decide +kernel
theorem sourceP369L1430S2O0 : source (369,1430,2,0) = some P369L1430S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,1406,1,0) ∨ k = (369,1406,2,0) ∨ k = (369,1406,4,0) ∨ k = (369,1406,8,0) ∨ k = (369,1427,2,0) ∨ k = (369,1427,3,0) ∨ k = (369,1427,4,0) ∨ k = (369,1427,6,0) ∨ k = (369,1427,8,0) ∨ k = (369,1427,9,0) ∨ k = (369,1427,10,0) ∨ k = (369,1427,11,0) ∨ k = (369,1427,13,0) ∨ k = (369,1430,0,0) ∨ k = (369,1430,1,0) ∨ k = (369,1430,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L1406S1O0.box = b := Option.some.inj (sourceP369L1406S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0008.rowP369L1406S1O0 p w inside
  · subst k
    have same : P369L1406S2O0.box = b := Option.some.inj (sourceP369L1406S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0008.rowP369L1406S2O0 p w inside
  · subst k
    have same : P369L1406S4O0.box = b := Option.some.inj (sourceP369L1406S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0008.rowP369L1406S4O0 p w inside
  · subst k
    have same : P369L1406S8O0.box = b := Option.some.inj (sourceP369L1406S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0008.rowP369L1406S8O0 p w inside
  · subst k
    have same : P369L1427S2O0.box = b := Option.some.inj (sourceP369L1427S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0008.rowP369L1427S2O0 p w inside
  · subst k
    have same : P369L1427S3O0.box = b := Option.some.inj (sourceP369L1427S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0008.rowP369L1427S3O0 p w inside
  · subst k
    have same : P369L1427S4O0.box = b := Option.some.inj (sourceP369L1427S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0008.rowP369L1427S4O0 p w inside
  · subst k
    have same : P369L1427S6O0.box = b := Option.some.inj (sourceP369L1427S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0008.rowP369L1427S6O0 p w inside
  · subst k
    have same : P369L1427S8O0.box = b := Option.some.inj (sourceP369L1427S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0008.rowP369L1427S8O0 p w inside
  · subst k
    have same : P369L1427S9O0.box = b := Option.some.inj (sourceP369L1427S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0008.rowP369L1427S9O0 p w inside
  · subst k
    have same : P369L1427S10O0.box = b := Option.some.inj (sourceP369L1427S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0008.rowP369L1427S10O0 p w inside
  · subst k
    have same : P369L1427S11O0.box = b := Option.some.inj (sourceP369L1427S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0008.rowP369L1427S11O0 p w inside
  · subst k
    have same : P369L1427S13O0.box = b := Option.some.inj (sourceP369L1427S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0008.rowP369L1427S13O0 p w inside
  · subst k
    have same : P369L1430S0O0.box = b := Option.some.inj (sourceP369L1430S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0008.rowP369L1430S0O0 p w inside
  · subst k
    have same : P369L1430S1O0.box = b := Option.some.inj (sourceP369L1430S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0008.rowP369L1430S1O0 p w inside
  · subst k
    have same : P369L1430S2O0.box = b := Option.some.inj (sourceP369L1430S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0008.rowP369L1430S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0008
