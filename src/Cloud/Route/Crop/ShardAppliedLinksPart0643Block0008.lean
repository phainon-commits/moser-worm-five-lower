import Cloud.Route.Crop.AppliedLinksPart0643Block0008
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((643,3806,0,0),P643L3806S0O0.box),((643,3806,1,0),P643L3806S1O0.box),((643,3806,2,0),P643L3806S2O0.box),((643,3886,0,0),P643L3886S0O0.box),((643,3886,1,0),P643L3886S1O0.box),((643,4045,0,0),P643L4045S0O0.box),((643,4045,2,0),P643L4045S2O0.box),((643,4045,3,0),P643L4045S3O0.box),((643,4045,4,0),P643L4045S4O0.box),((643,4045,5,0),P643L4045S5O0.box),((643,4101,0,0),P643L4101S0O0.box),((643,4101,1,0),P643L4101S1O0.box),((643,4101,3,0),P643L4101S3O0.box),((643,4101,4,0),P643L4101S4O0.box),((643,4101,5,0),P643L4101S5O0.box),((643,4101,6,0),P643L4101S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP643L3806S0O0 : source (643,3806,0,0) = some P643L3806S0O0.box := by decide +kernel
theorem sourceP643L3806S1O0 : source (643,3806,1,0) = some P643L3806S1O0.box := by decide +kernel
theorem sourceP643L3806S2O0 : source (643,3806,2,0) = some P643L3806S2O0.box := by decide +kernel
theorem sourceP643L3886S0O0 : source (643,3886,0,0) = some P643L3886S0O0.box := by decide +kernel
theorem sourceP643L3886S1O0 : source (643,3886,1,0) = some P643L3886S1O0.box := by decide +kernel
theorem sourceP643L4045S0O0 : source (643,4045,0,0) = some P643L4045S0O0.box := by decide +kernel
theorem sourceP643L4045S2O0 : source (643,4045,2,0) = some P643L4045S2O0.box := by decide +kernel
theorem sourceP643L4045S3O0 : source (643,4045,3,0) = some P643L4045S3O0.box := by decide +kernel
theorem sourceP643L4045S4O0 : source (643,4045,4,0) = some P643L4045S4O0.box := by decide +kernel
theorem sourceP643L4045S5O0 : source (643,4045,5,0) = some P643L4045S5O0.box := by decide +kernel
theorem sourceP643L4101S0O0 : source (643,4101,0,0) = some P643L4101S0O0.box := by decide +kernel
theorem sourceP643L4101S1O0 : source (643,4101,1,0) = some P643L4101S1O0.box := by decide +kernel
theorem sourceP643L4101S3O0 : source (643,4101,3,0) = some P643L4101S3O0.box := by decide +kernel
theorem sourceP643L4101S4O0 : source (643,4101,4,0) = some P643L4101S4O0.box := by decide +kernel
theorem sourceP643L4101S5O0 : source (643,4101,5,0) = some P643L4101S5O0.box := by decide +kernel
theorem sourceP643L4101S6O0 : source (643,4101,6,0) = some P643L4101S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (643,3806,0,0) ∨ k = (643,3806,1,0) ∨ k = (643,3806,2,0) ∨ k = (643,3886,0,0) ∨ k = (643,3886,1,0) ∨ k = (643,4045,0,0) ∨ k = (643,4045,2,0) ∨ k = (643,4045,3,0) ∨ k = (643,4045,4,0) ∨ k = (643,4045,5,0) ∨ k = (643,4101,0,0) ∨ k = (643,4101,1,0) ∨ k = (643,4101,3,0) ∨ k = (643,4101,4,0) ∨ k = (643,4101,5,0) ∨ k = (643,4101,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0643.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P643L3806S0O0.box = b := Option.some.inj (sourceP643L3806S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0008.rowP643L3806S0O0 p w inside
  · subst k
    have same : P643L3806S1O0.box = b := Option.some.inj (sourceP643L3806S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0008.rowP643L3806S1O0 p w inside
  · subst k
    have same : P643L3806S2O0.box = b := Option.some.inj (sourceP643L3806S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0008.rowP643L3806S2O0 p w inside
  · subst k
    have same : P643L3886S0O0.box = b := Option.some.inj (sourceP643L3886S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0008.rowP643L3886S0O0 p w inside
  · subst k
    have same : P643L3886S1O0.box = b := Option.some.inj (sourceP643L3886S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0008.rowP643L3886S1O0 p w inside
  · subst k
    have same : P643L4045S0O0.box = b := Option.some.inj (sourceP643L4045S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0008.rowP643L4045S0O0 p w inside
  · subst k
    have same : P643L4045S2O0.box = b := Option.some.inj (sourceP643L4045S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0008.rowP643L4045S2O0 p w inside
  · subst k
    have same : P643L4045S3O0.box = b := Option.some.inj (sourceP643L4045S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0008.rowP643L4045S3O0 p w inside
  · subst k
    have same : P643L4045S4O0.box = b := Option.some.inj (sourceP643L4045S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0008.rowP643L4045S4O0 p w inside
  · subst k
    have same : P643L4045S5O0.box = b := Option.some.inj (sourceP643L4045S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0008.rowP643L4045S5O0 p w inside
  · subst k
    have same : P643L4101S0O0.box = b := Option.some.inj (sourceP643L4101S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0008.rowP643L4101S0O0 p w inside
  · subst k
    have same : P643L4101S1O0.box = b := Option.some.inj (sourceP643L4101S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0008.rowP643L4101S1O0 p w inside
  · subst k
    have same : P643L4101S3O0.box = b := Option.some.inj (sourceP643L4101S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0008.rowP643L4101S3O0 p w inside
  · subst k
    have same : P643L4101S4O0.box = b := Option.some.inj (sourceP643L4101S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0008.rowP643L4101S4O0 p w inside
  · subst k
    have same : P643L4101S5O0.box = b := Option.some.inj (sourceP643L4101S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0008.rowP643L4101S5O0 p w inside
  · subst k
    have same : P643L4101S6O0.box = b := Option.some.inj (sourceP643L4101S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0008.rowP643L4101S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0008
