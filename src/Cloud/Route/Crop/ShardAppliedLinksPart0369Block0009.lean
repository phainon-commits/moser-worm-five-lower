import Cloud.Route.Crop.AppliedLinksPart0369Block0009
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,1431,1,0),P369L1431S1O0.box),((369,1431,7,0),P369L1431S7O0.box),((369,1434,7,0),P369L1434S7O0.box),((369,1434,8,0),P369L1434S8O0.box),((369,1434,9,0),P369L1434S9O0.box),((369,1434,10,0),P369L1434S10O0.box),((369,1434,11,0),P369L1434S11O0.box),((369,1434,18,0),P369L1434S18O0.box),((369,1458,0,0),P369L1458S0O0.box),((369,1458,3,0),P369L1458S3O0.box),((369,1458,4,0),P369L1458S4O0.box),((369,1458,9,0),P369L1458S9O0.box),((369,1458,10,0),P369L1458S10O0.box),((369,1469,0,0),P369L1469S0O0.box),((369,1469,1,0),P369L1469S1O0.box),((369,1471,0,0),P369L1471S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L1431S1O0 : source (369,1431,1,0) = some P369L1431S1O0.box := by decide +kernel
theorem sourceP369L1431S7O0 : source (369,1431,7,0) = some P369L1431S7O0.box := by decide +kernel
theorem sourceP369L1434S7O0 : source (369,1434,7,0) = some P369L1434S7O0.box := by decide +kernel
theorem sourceP369L1434S8O0 : source (369,1434,8,0) = some P369L1434S8O0.box := by decide +kernel
theorem sourceP369L1434S9O0 : source (369,1434,9,0) = some P369L1434S9O0.box := by decide +kernel
theorem sourceP369L1434S10O0 : source (369,1434,10,0) = some P369L1434S10O0.box := by decide +kernel
theorem sourceP369L1434S11O0 : source (369,1434,11,0) = some P369L1434S11O0.box := by decide +kernel
theorem sourceP369L1434S18O0 : source (369,1434,18,0) = some P369L1434S18O0.box := by decide +kernel
theorem sourceP369L1458S0O0 : source (369,1458,0,0) = some P369L1458S0O0.box := by decide +kernel
theorem sourceP369L1458S3O0 : source (369,1458,3,0) = some P369L1458S3O0.box := by decide +kernel
theorem sourceP369L1458S4O0 : source (369,1458,4,0) = some P369L1458S4O0.box := by decide +kernel
theorem sourceP369L1458S9O0 : source (369,1458,9,0) = some P369L1458S9O0.box := by decide +kernel
theorem sourceP369L1458S10O0 : source (369,1458,10,0) = some P369L1458S10O0.box := by decide +kernel
theorem sourceP369L1469S0O0 : source (369,1469,0,0) = some P369L1469S0O0.box := by decide +kernel
theorem sourceP369L1469S1O0 : source (369,1469,1,0) = some P369L1469S1O0.box := by decide +kernel
theorem sourceP369L1471S0O0 : source (369,1471,0,0) = some P369L1471S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,1431,1,0) ∨ k = (369,1431,7,0) ∨ k = (369,1434,7,0) ∨ k = (369,1434,8,0) ∨ k = (369,1434,9,0) ∨ k = (369,1434,10,0) ∨ k = (369,1434,11,0) ∨ k = (369,1434,18,0) ∨ k = (369,1458,0,0) ∨ k = (369,1458,3,0) ∨ k = (369,1458,4,0) ∨ k = (369,1458,9,0) ∨ k = (369,1458,10,0) ∨ k = (369,1469,0,0) ∨ k = (369,1469,1,0) ∨ k = (369,1471,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L1431S1O0.box = b := Option.some.inj (sourceP369L1431S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0009.rowP369L1431S1O0 p w inside
  · subst k
    have same : P369L1431S7O0.box = b := Option.some.inj (sourceP369L1431S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0009.rowP369L1431S7O0 p w inside
  · subst k
    have same : P369L1434S7O0.box = b := Option.some.inj (sourceP369L1434S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0009.rowP369L1434S7O0 p w inside
  · subst k
    have same : P369L1434S8O0.box = b := Option.some.inj (sourceP369L1434S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0009.rowP369L1434S8O0 p w inside
  · subst k
    have same : P369L1434S9O0.box = b := Option.some.inj (sourceP369L1434S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0009.rowP369L1434S9O0 p w inside
  · subst k
    have same : P369L1434S10O0.box = b := Option.some.inj (sourceP369L1434S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0009.rowP369L1434S10O0 p w inside
  · subst k
    have same : P369L1434S11O0.box = b := Option.some.inj (sourceP369L1434S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0009.rowP369L1434S11O0 p w inside
  · subst k
    have same : P369L1434S18O0.box = b := Option.some.inj (sourceP369L1434S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0009.rowP369L1434S18O0 p w inside
  · subst k
    have same : P369L1458S0O0.box = b := Option.some.inj (sourceP369L1458S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0009.rowP369L1458S0O0 p w inside
  · subst k
    have same : P369L1458S3O0.box = b := Option.some.inj (sourceP369L1458S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0009.rowP369L1458S3O0 p w inside
  · subst k
    have same : P369L1458S4O0.box = b := Option.some.inj (sourceP369L1458S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0009.rowP369L1458S4O0 p w inside
  · subst k
    have same : P369L1458S9O0.box = b := Option.some.inj (sourceP369L1458S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0009.rowP369L1458S9O0 p w inside
  · subst k
    have same : P369L1458S10O0.box = b := Option.some.inj (sourceP369L1458S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0009.rowP369L1458S10O0 p w inside
  · subst k
    have same : P369L1469S0O0.box = b := Option.some.inj (sourceP369L1469S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0009.rowP369L1469S0O0 p w inside
  · subst k
    have same : P369L1469S1O0.box = b := Option.some.inj (sourceP369L1469S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0009.rowP369L1469S1O0 p w inside
  · subst k
    have same : P369L1471S0O0.box = b := Option.some.inj (sourceP369L1471S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0009.rowP369L1471S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0009
