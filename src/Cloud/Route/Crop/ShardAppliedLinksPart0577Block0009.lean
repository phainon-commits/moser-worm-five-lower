import Cloud.Route.Crop.AppliedLinksPart0577Block0009
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((577,584,3,0),P577L584S3O0.box),((577,584,4,0),P577L584S4O0.box),((577,585,3,0),P577L585S3O0.box),((577,585,4,0),P577L585S4O0.box),((577,586,0,0),P577L586S0O0.box),((577,586,2,0),P577L586S2O0.box),((577,586,3,0),P577L586S3O0.box),((577,598,0,0),P577L598S0O0.box),((577,598,1,0),P577L598S1O0.box),((577,598,2,0),P577L598S2O0.box),((577,641,3,0),P577L641S3O0.box),((577,757,0,0),P577L757S0O0.box),((577,761,0,0),P577L761S0O0.box),((577,763,1,0),P577L763S1O0.box),((577,763,3,0),P577L763S3O0.box),((577,806,1,0),P577L806S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP577L584S3O0 : source (577,584,3,0) = some P577L584S3O0.box := by decide +kernel
theorem sourceP577L584S4O0 : source (577,584,4,0) = some P577L584S4O0.box := by decide +kernel
theorem sourceP577L585S3O0 : source (577,585,3,0) = some P577L585S3O0.box := by decide +kernel
theorem sourceP577L585S4O0 : source (577,585,4,0) = some P577L585S4O0.box := by decide +kernel
theorem sourceP577L586S0O0 : source (577,586,0,0) = some P577L586S0O0.box := by decide +kernel
theorem sourceP577L586S2O0 : source (577,586,2,0) = some P577L586S2O0.box := by decide +kernel
theorem sourceP577L586S3O0 : source (577,586,3,0) = some P577L586S3O0.box := by decide +kernel
theorem sourceP577L598S0O0 : source (577,598,0,0) = some P577L598S0O0.box := by decide +kernel
theorem sourceP577L598S1O0 : source (577,598,1,0) = some P577L598S1O0.box := by decide +kernel
theorem sourceP577L598S2O0 : source (577,598,2,0) = some P577L598S2O0.box := by decide +kernel
theorem sourceP577L641S3O0 : source (577,641,3,0) = some P577L641S3O0.box := by decide +kernel
theorem sourceP577L757S0O0 : source (577,757,0,0) = some P577L757S0O0.box := by decide +kernel
theorem sourceP577L761S0O0 : source (577,761,0,0) = some P577L761S0O0.box := by decide +kernel
theorem sourceP577L763S1O0 : source (577,763,1,0) = some P577L763S1O0.box := by decide +kernel
theorem sourceP577L763S3O0 : source (577,763,3,0) = some P577L763S3O0.box := by decide +kernel
theorem sourceP577L806S1O0 : source (577,806,1,0) = some P577L806S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (577,584,3,0) ∨ k = (577,584,4,0) ∨ k = (577,585,3,0) ∨ k = (577,585,4,0) ∨ k = (577,586,0,0) ∨ k = (577,586,2,0) ∨ k = (577,586,3,0) ∨ k = (577,598,0,0) ∨ k = (577,598,1,0) ∨ k = (577,598,2,0) ∨ k = (577,641,3,0) ∨ k = (577,757,0,0) ∨ k = (577,761,0,0) ∨ k = (577,763,1,0) ∨ k = (577,763,3,0) ∨ k = (577,806,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0577.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P577L584S3O0.box = b := Option.some.inj (sourceP577L584S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0009.rowP577L584S3O0 p w inside
  · subst k
    have same : P577L584S4O0.box = b := Option.some.inj (sourceP577L584S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0009.rowP577L584S4O0 p w inside
  · subst k
    have same : P577L585S3O0.box = b := Option.some.inj (sourceP577L585S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0009.rowP577L585S3O0 p w inside
  · subst k
    have same : P577L585S4O0.box = b := Option.some.inj (sourceP577L585S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0009.rowP577L585S4O0 p w inside
  · subst k
    have same : P577L586S0O0.box = b := Option.some.inj (sourceP577L586S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0009.rowP577L586S0O0 p w inside
  · subst k
    have same : P577L586S2O0.box = b := Option.some.inj (sourceP577L586S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0009.rowP577L586S2O0 p w inside
  · subst k
    have same : P577L586S3O0.box = b := Option.some.inj (sourceP577L586S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0009.rowP577L586S3O0 p w inside
  · subst k
    have same : P577L598S0O0.box = b := Option.some.inj (sourceP577L598S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0009.rowP577L598S0O0 p w inside
  · subst k
    have same : P577L598S1O0.box = b := Option.some.inj (sourceP577L598S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0009.rowP577L598S1O0 p w inside
  · subst k
    have same : P577L598S2O0.box = b := Option.some.inj (sourceP577L598S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0009.rowP577L598S2O0 p w inside
  · subst k
    have same : P577L641S3O0.box = b := Option.some.inj (sourceP577L641S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0009.rowP577L641S3O0 p w inside
  · subst k
    have same : P577L757S0O0.box = b := Option.some.inj (sourceP577L757S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0009.rowP577L757S0O0 p w inside
  · subst k
    have same : P577L761S0O0.box = b := Option.some.inj (sourceP577L761S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0009.rowP577L761S0O0 p w inside
  · subst k
    have same : P577L763S1O0.box = b := Option.some.inj (sourceP577L763S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0009.rowP577L763S1O0 p w inside
  · subst k
    have same : P577L763S3O0.box = b := Option.some.inj (sourceP577L763S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0009.rowP577L763S3O0 p w inside
  · subst k
    have same : P577L806S1O0.box = b := Option.some.inj (sourceP577L806S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0009.rowP577L806S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0009
