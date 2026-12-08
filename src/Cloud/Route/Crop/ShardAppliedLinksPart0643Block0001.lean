import Cloud.Route.Crop.AppliedLinksPart0643Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((643,2016,5,0),P643L2016S5O0.box),((643,2016,6,0),P643L2016S6O0.box),((643,2016,7,0),P643L2016S7O0.box),((643,2016,8,0),P643L2016S8O0.box),((643,2016,9,0),P643L2016S9O0.box),((643,2016,12,0),P643L2016S12O0.box),((643,2016,13,0),P643L2016S13O0.box),((643,2052,0,0),P643L2052S0O0.box),((643,2052,1,0),P643L2052S1O0.box),((643,2052,2,0),P643L2052S2O0.box),((643,2052,3,0),P643L2052S3O0.box),((643,2104,0,0),P643L2104S0O0.box),((643,2104,1,0),P643L2104S1O0.box),((643,2104,2,0),P643L2104S2O0.box),((643,2104,3,0),P643L2104S3O0.box),((643,2282,0,0),P643L2282S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP643L2016S5O0 : source (643,2016,5,0) = some P643L2016S5O0.box := by decide +kernel
theorem sourceP643L2016S6O0 : source (643,2016,6,0) = some P643L2016S6O0.box := by decide +kernel
theorem sourceP643L2016S7O0 : source (643,2016,7,0) = some P643L2016S7O0.box := by decide +kernel
theorem sourceP643L2016S8O0 : source (643,2016,8,0) = some P643L2016S8O0.box := by decide +kernel
theorem sourceP643L2016S9O0 : source (643,2016,9,0) = some P643L2016S9O0.box := by decide +kernel
theorem sourceP643L2016S12O0 : source (643,2016,12,0) = some P643L2016S12O0.box := by decide +kernel
theorem sourceP643L2016S13O0 : source (643,2016,13,0) = some P643L2016S13O0.box := by decide +kernel
theorem sourceP643L2052S0O0 : source (643,2052,0,0) = some P643L2052S0O0.box := by decide +kernel
theorem sourceP643L2052S1O0 : source (643,2052,1,0) = some P643L2052S1O0.box := by decide +kernel
theorem sourceP643L2052S2O0 : source (643,2052,2,0) = some P643L2052S2O0.box := by decide +kernel
theorem sourceP643L2052S3O0 : source (643,2052,3,0) = some P643L2052S3O0.box := by decide +kernel
theorem sourceP643L2104S0O0 : source (643,2104,0,0) = some P643L2104S0O0.box := by decide +kernel
theorem sourceP643L2104S1O0 : source (643,2104,1,0) = some P643L2104S1O0.box := by decide +kernel
theorem sourceP643L2104S2O0 : source (643,2104,2,0) = some P643L2104S2O0.box := by decide +kernel
theorem sourceP643L2104S3O0 : source (643,2104,3,0) = some P643L2104S3O0.box := by decide +kernel
theorem sourceP643L2282S0O0 : source (643,2282,0,0) = some P643L2282S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (643,2016,5,0) ∨ k = (643,2016,6,0) ∨ k = (643,2016,7,0) ∨ k = (643,2016,8,0) ∨ k = (643,2016,9,0) ∨ k = (643,2016,12,0) ∨ k = (643,2016,13,0) ∨ k = (643,2052,0,0) ∨ k = (643,2052,1,0) ∨ k = (643,2052,2,0) ∨ k = (643,2052,3,0) ∨ k = (643,2104,0,0) ∨ k = (643,2104,1,0) ∨ k = (643,2104,2,0) ∨ k = (643,2104,3,0) ∨ k = (643,2282,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0643.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P643L2016S5O0.box = b := Option.some.inj (sourceP643L2016S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0001.rowP643L2016S5O0 p w inside
  · subst k
    have same : P643L2016S6O0.box = b := Option.some.inj (sourceP643L2016S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0001.rowP643L2016S6O0 p w inside
  · subst k
    have same : P643L2016S7O0.box = b := Option.some.inj (sourceP643L2016S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0001.rowP643L2016S7O0 p w inside
  · subst k
    have same : P643L2016S8O0.box = b := Option.some.inj (sourceP643L2016S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0001.rowP643L2016S8O0 p w inside
  · subst k
    have same : P643L2016S9O0.box = b := Option.some.inj (sourceP643L2016S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0001.rowP643L2016S9O0 p w inside
  · subst k
    have same : P643L2016S12O0.box = b := Option.some.inj (sourceP643L2016S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0001.rowP643L2016S12O0 p w inside
  · subst k
    have same : P643L2016S13O0.box = b := Option.some.inj (sourceP643L2016S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0001.rowP643L2016S13O0 p w inside
  · subst k
    have same : P643L2052S0O0.box = b := Option.some.inj (sourceP643L2052S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0001.rowP643L2052S0O0 p w inside
  · subst k
    have same : P643L2052S1O0.box = b := Option.some.inj (sourceP643L2052S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0001.rowP643L2052S1O0 p w inside
  · subst k
    have same : P643L2052S2O0.box = b := Option.some.inj (sourceP643L2052S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0001.rowP643L2052S2O0 p w inside
  · subst k
    have same : P643L2052S3O0.box = b := Option.some.inj (sourceP643L2052S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0001.rowP643L2052S3O0 p w inside
  · subst k
    have same : P643L2104S0O0.box = b := Option.some.inj (sourceP643L2104S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0001.rowP643L2104S0O0 p w inside
  · subst k
    have same : P643L2104S1O0.box = b := Option.some.inj (sourceP643L2104S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0001.rowP643L2104S1O0 p w inside
  · subst k
    have same : P643L2104S2O0.box = b := Option.some.inj (sourceP643L2104S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0001.rowP643L2104S2O0 p w inside
  · subst k
    have same : P643L2104S3O0.box = b := Option.some.inj (sourceP643L2104S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0001.rowP643L2104S3O0 p w inside
  · subst k
    have same : P643L2282S0O0.box = b := Option.some.inj (sourceP643L2282S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0001.rowP643L2282S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0001
