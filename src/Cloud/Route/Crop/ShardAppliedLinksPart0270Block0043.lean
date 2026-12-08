import Cloud.Route.Crop.AppliedLinksPart0270Block0043
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0043
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,9835,2,0),P270L9835S2O0.box),((270,9835,3,0),P270L9835S3O0.box),((270,9835,7,0),P270L9835S7O0.box),((270,9836,1,0),P270L9836S1O0.box),((270,9836,7,0),P270L9836S7O0.box),((270,9837,0,0),P270L9837S0O0.box),((270,9842,0,0),P270L9842S0O0.box),((270,9842,1,0),P270L9842S1O0.box),((270,9857,1,0),P270L9857S1O0.box),((270,9857,3,0),P270L9857S3O0.box),((270,9864,4,0),P270L9864S4O0.box),((270,9870,0,0),P270L9870S0O0.box),((270,9870,1,0),P270L9870S1O0.box),((270,9870,3,0),P270L9870S3O0.box),((270,9870,5,0),P270L9870S5O0.box),((270,9877,5,0),P270L9877S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L9835S2O0 : source (270,9835,2,0) = some P270L9835S2O0.box := by decide +kernel
theorem sourceP270L9835S3O0 : source (270,9835,3,0) = some P270L9835S3O0.box := by decide +kernel
theorem sourceP270L9835S7O0 : source (270,9835,7,0) = some P270L9835S7O0.box := by decide +kernel
theorem sourceP270L9836S1O0 : source (270,9836,1,0) = some P270L9836S1O0.box := by decide +kernel
theorem sourceP270L9836S7O0 : source (270,9836,7,0) = some P270L9836S7O0.box := by decide +kernel
theorem sourceP270L9837S0O0 : source (270,9837,0,0) = some P270L9837S0O0.box := by decide +kernel
theorem sourceP270L9842S0O0 : source (270,9842,0,0) = some P270L9842S0O0.box := by decide +kernel
theorem sourceP270L9842S1O0 : source (270,9842,1,0) = some P270L9842S1O0.box := by decide +kernel
theorem sourceP270L9857S1O0 : source (270,9857,1,0) = some P270L9857S1O0.box := by decide +kernel
theorem sourceP270L9857S3O0 : source (270,9857,3,0) = some P270L9857S3O0.box := by decide +kernel
theorem sourceP270L9864S4O0 : source (270,9864,4,0) = some P270L9864S4O0.box := by decide +kernel
theorem sourceP270L9870S0O0 : source (270,9870,0,0) = some P270L9870S0O0.box := by decide +kernel
theorem sourceP270L9870S1O0 : source (270,9870,1,0) = some P270L9870S1O0.box := by decide +kernel
theorem sourceP270L9870S3O0 : source (270,9870,3,0) = some P270L9870S3O0.box := by decide +kernel
theorem sourceP270L9870S5O0 : source (270,9870,5,0) = some P270L9870S5O0.box := by decide +kernel
theorem sourceP270L9877S5O0 : source (270,9877,5,0) = some P270L9877S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,9835,2,0) ∨ k = (270,9835,3,0) ∨ k = (270,9835,7,0) ∨ k = (270,9836,1,0) ∨ k = (270,9836,7,0) ∨ k = (270,9837,0,0) ∨ k = (270,9842,0,0) ∨ k = (270,9842,1,0) ∨ k = (270,9857,1,0) ∨ k = (270,9857,3,0) ∨ k = (270,9864,4,0) ∨ k = (270,9870,0,0) ∨ k = (270,9870,1,0) ∨ k = (270,9870,3,0) ∨ k = (270,9870,5,0) ∨ k = (270,9877,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L9835S2O0.box = b := Option.some.inj (sourceP270L9835S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0043.rowP270L9835S2O0 p w inside
  · subst k
    have same : P270L9835S3O0.box = b := Option.some.inj (sourceP270L9835S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0043.rowP270L9835S3O0 p w inside
  · subst k
    have same : P270L9835S7O0.box = b := Option.some.inj (sourceP270L9835S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0043.rowP270L9835S7O0 p w inside
  · subst k
    have same : P270L9836S1O0.box = b := Option.some.inj (sourceP270L9836S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0043.rowP270L9836S1O0 p w inside
  · subst k
    have same : P270L9836S7O0.box = b := Option.some.inj (sourceP270L9836S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0043.rowP270L9836S7O0 p w inside
  · subst k
    have same : P270L9837S0O0.box = b := Option.some.inj (sourceP270L9837S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0043.rowP270L9837S0O0 p w inside
  · subst k
    have same : P270L9842S0O0.box = b := Option.some.inj (sourceP270L9842S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0043.rowP270L9842S0O0 p w inside
  · subst k
    have same : P270L9842S1O0.box = b := Option.some.inj (sourceP270L9842S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0043.rowP270L9842S1O0 p w inside
  · subst k
    have same : P270L9857S1O0.box = b := Option.some.inj (sourceP270L9857S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0043.rowP270L9857S1O0 p w inside
  · subst k
    have same : P270L9857S3O0.box = b := Option.some.inj (sourceP270L9857S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0043.rowP270L9857S3O0 p w inside
  · subst k
    have same : P270L9864S4O0.box = b := Option.some.inj (sourceP270L9864S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0043.rowP270L9864S4O0 p w inside
  · subst k
    have same : P270L9870S0O0.box = b := Option.some.inj (sourceP270L9870S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0043.rowP270L9870S0O0 p w inside
  · subst k
    have same : P270L9870S1O0.box = b := Option.some.inj (sourceP270L9870S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0043.rowP270L9870S1O0 p w inside
  · subst k
    have same : P270L9870S3O0.box = b := Option.some.inj (sourceP270L9870S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0043.rowP270L9870S3O0 p w inside
  · subst k
    have same : P270L9870S5O0.box = b := Option.some.inj (sourceP270L9870S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0043.rowP270L9870S5O0 p w inside
  · subst k
    have same : P270L9877S5O0.box = b := Option.some.inj (sourceP270L9877S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0043.rowP270L9877S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0043
