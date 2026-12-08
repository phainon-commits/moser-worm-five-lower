import Cloud.Route.Crop.AppliedLinksPart0527Block0030
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0030
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,2491,9,0),P527L2491S9O0.box),((527,2491,10,0),P527L2491S10O0.box),((527,2491,12,0),P527L2491S12O0.box),((527,2491,17,0),P527L2491S17O0.box),((527,2491,18,0),P527L2491S18O0.box),((527,2491,19,0),P527L2491S19O0.box),((527,2491,21,0),P527L2491S21O0.box),((527,2491,22,0),P527L2491S22O0.box),((527,2491,27,0),P527L2491S27O0.box),((527,2491,28,0),P527L2491S28O0.box),((527,2492,3,0),P527L2492S3O0.box),((527,2493,0,0),P527L2493S0O0.box),((527,2493,1,0),P527L2493S1O0.box),((527,2493,4,0),P527L2493S4O0.box),((527,2493,5,0),P527L2493S5O0.box),((527,2493,6,0),P527L2493S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L2491S9O0 : source (527,2491,9,0) = some P527L2491S9O0.box := by decide +kernel
theorem sourceP527L2491S10O0 : source (527,2491,10,0) = some P527L2491S10O0.box := by decide +kernel
theorem sourceP527L2491S12O0 : source (527,2491,12,0) = some P527L2491S12O0.box := by decide +kernel
theorem sourceP527L2491S17O0 : source (527,2491,17,0) = some P527L2491S17O0.box := by decide +kernel
theorem sourceP527L2491S18O0 : source (527,2491,18,0) = some P527L2491S18O0.box := by decide +kernel
theorem sourceP527L2491S19O0 : source (527,2491,19,0) = some P527L2491S19O0.box := by decide +kernel
theorem sourceP527L2491S21O0 : source (527,2491,21,0) = some P527L2491S21O0.box := by decide +kernel
theorem sourceP527L2491S22O0 : source (527,2491,22,0) = some P527L2491S22O0.box := by decide +kernel
theorem sourceP527L2491S27O0 : source (527,2491,27,0) = some P527L2491S27O0.box := by decide +kernel
theorem sourceP527L2491S28O0 : source (527,2491,28,0) = some P527L2491S28O0.box := by decide +kernel
theorem sourceP527L2492S3O0 : source (527,2492,3,0) = some P527L2492S3O0.box := by decide +kernel
theorem sourceP527L2493S0O0 : source (527,2493,0,0) = some P527L2493S0O0.box := by decide +kernel
theorem sourceP527L2493S1O0 : source (527,2493,1,0) = some P527L2493S1O0.box := by decide +kernel
theorem sourceP527L2493S4O0 : source (527,2493,4,0) = some P527L2493S4O0.box := by decide +kernel
theorem sourceP527L2493S5O0 : source (527,2493,5,0) = some P527L2493S5O0.box := by decide +kernel
theorem sourceP527L2493S6O0 : source (527,2493,6,0) = some P527L2493S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,2491,9,0) ∨ k = (527,2491,10,0) ∨ k = (527,2491,12,0) ∨ k = (527,2491,17,0) ∨ k = (527,2491,18,0) ∨ k = (527,2491,19,0) ∨ k = (527,2491,21,0) ∨ k = (527,2491,22,0) ∨ k = (527,2491,27,0) ∨ k = (527,2491,28,0) ∨ k = (527,2492,3,0) ∨ k = (527,2493,0,0) ∨ k = (527,2493,1,0) ∨ k = (527,2493,4,0) ∨ k = (527,2493,5,0) ∨ k = (527,2493,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L2491S9O0.box = b := Option.some.inj (sourceP527L2491S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0030.rowP527L2491S9O0 p w inside
  · subst k
    have same : P527L2491S10O0.box = b := Option.some.inj (sourceP527L2491S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0030.rowP527L2491S10O0 p w inside
  · subst k
    have same : P527L2491S12O0.box = b := Option.some.inj (sourceP527L2491S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0030.rowP527L2491S12O0 p w inside
  · subst k
    have same : P527L2491S17O0.box = b := Option.some.inj (sourceP527L2491S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0030.rowP527L2491S17O0 p w inside
  · subst k
    have same : P527L2491S18O0.box = b := Option.some.inj (sourceP527L2491S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0030.rowP527L2491S18O0 p w inside
  · subst k
    have same : P527L2491S19O0.box = b := Option.some.inj (sourceP527L2491S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0030.rowP527L2491S19O0 p w inside
  · subst k
    have same : P527L2491S21O0.box = b := Option.some.inj (sourceP527L2491S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0030.rowP527L2491S21O0 p w inside
  · subst k
    have same : P527L2491S22O0.box = b := Option.some.inj (sourceP527L2491S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0030.rowP527L2491S22O0 p w inside
  · subst k
    have same : P527L2491S27O0.box = b := Option.some.inj (sourceP527L2491S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0030.rowP527L2491S27O0 p w inside
  · subst k
    have same : P527L2491S28O0.box = b := Option.some.inj (sourceP527L2491S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0030.rowP527L2491S28O0 p w inside
  · subst k
    have same : P527L2492S3O0.box = b := Option.some.inj (sourceP527L2492S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0030.rowP527L2492S3O0 p w inside
  · subst k
    have same : P527L2493S0O0.box = b := Option.some.inj (sourceP527L2493S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0030.rowP527L2493S0O0 p w inside
  · subst k
    have same : P527L2493S1O0.box = b := Option.some.inj (sourceP527L2493S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0030.rowP527L2493S1O0 p w inside
  · subst k
    have same : P527L2493S4O0.box = b := Option.some.inj (sourceP527L2493S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0030.rowP527L2493S4O0 p w inside
  · subst k
    have same : P527L2493S5O0.box = b := Option.some.inj (sourceP527L2493S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0030.rowP527L2493S5O0 p w inside
  · subst k
    have same : P527L2493S6O0.box = b := Option.some.inj (sourceP527L2493S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0030.rowP527L2493S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0030
