import Cloud.Route.Crop.AppliedLinksPart0784Block0014
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,10793,8,0),P784L10793S8O0.box),((784,10793,9,0),P784L10793S9O0.box),((784,10794,7,0),P784L10794S7O0.box),((784,10801,23,0),P784L10801S23O0.box),((784,10810,12,0),P784L10810S12O0.box),((784,10812,11,0),P784L10812S11O0.box),((784,10823,0,0),P784L10823S0O0.box),((784,10823,1,0),P784L10823S1O0.box),((784,10823,24,0),P784L10823S24O0.box),((784,10825,2,0),P784L10825S2O0.box),((784,10825,3,0),P784L10825S3O0.box),((784,10825,5,0),P784L10825S5O0.box),((784,10829,7,0),P784L10829S7O0.box),((784,10829,9,0),P784L10829S9O0.box),((784,10833,2,0),P784L10833S2O0.box),((784,10833,5,0),P784L10833S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L10793S8O0 : source (784,10793,8,0) = some P784L10793S8O0.box := by decide +kernel
theorem sourceP784L10793S9O0 : source (784,10793,9,0) = some P784L10793S9O0.box := by decide +kernel
theorem sourceP784L10794S7O0 : source (784,10794,7,0) = some P784L10794S7O0.box := by decide +kernel
theorem sourceP784L10801S23O0 : source (784,10801,23,0) = some P784L10801S23O0.box := by decide +kernel
theorem sourceP784L10810S12O0 : source (784,10810,12,0) = some P784L10810S12O0.box := by decide +kernel
theorem sourceP784L10812S11O0 : source (784,10812,11,0) = some P784L10812S11O0.box := by decide +kernel
theorem sourceP784L10823S0O0 : source (784,10823,0,0) = some P784L10823S0O0.box := by decide +kernel
theorem sourceP784L10823S1O0 : source (784,10823,1,0) = some P784L10823S1O0.box := by decide +kernel
theorem sourceP784L10823S24O0 : source (784,10823,24,0) = some P784L10823S24O0.box := by decide +kernel
theorem sourceP784L10825S2O0 : source (784,10825,2,0) = some P784L10825S2O0.box := by decide +kernel
theorem sourceP784L10825S3O0 : source (784,10825,3,0) = some P784L10825S3O0.box := by decide +kernel
theorem sourceP784L10825S5O0 : source (784,10825,5,0) = some P784L10825S5O0.box := by decide +kernel
theorem sourceP784L10829S7O0 : source (784,10829,7,0) = some P784L10829S7O0.box := by decide +kernel
theorem sourceP784L10829S9O0 : source (784,10829,9,0) = some P784L10829S9O0.box := by decide +kernel
theorem sourceP784L10833S2O0 : source (784,10833,2,0) = some P784L10833S2O0.box := by decide +kernel
theorem sourceP784L10833S5O0 : source (784,10833,5,0) = some P784L10833S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,10793,8,0) ∨ k = (784,10793,9,0) ∨ k = (784,10794,7,0) ∨ k = (784,10801,23,0) ∨ k = (784,10810,12,0) ∨ k = (784,10812,11,0) ∨ k = (784,10823,0,0) ∨ k = (784,10823,1,0) ∨ k = (784,10823,24,0) ∨ k = (784,10825,2,0) ∨ k = (784,10825,3,0) ∨ k = (784,10825,5,0) ∨ k = (784,10829,7,0) ∨ k = (784,10829,9,0) ∨ k = (784,10833,2,0) ∨ k = (784,10833,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P784L10793S8O0.box = b := Option.some.inj (sourceP784L10793S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0014.rowP784L10793S8O0 p w inside
  · subst k
    have same : P784L10793S9O0.box = b := Option.some.inj (sourceP784L10793S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0014.rowP784L10793S9O0 p w inside
  · subst k
    have same : P784L10794S7O0.box = b := Option.some.inj (sourceP784L10794S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0014.rowP784L10794S7O0 p w inside
  · subst k
    have same : P784L10801S23O0.box = b := Option.some.inj (sourceP784L10801S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0014.rowP784L10801S23O0 p w inside
  · subst k
    have same : P784L10810S12O0.box = b := Option.some.inj (sourceP784L10810S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0014.rowP784L10810S12O0 p w inside
  · subst k
    have same : P784L10812S11O0.box = b := Option.some.inj (sourceP784L10812S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0014.rowP784L10812S11O0 p w inside
  · subst k
    have same : P784L10823S0O0.box = b := Option.some.inj (sourceP784L10823S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0014.rowP784L10823S0O0 p w inside
  · subst k
    have same : P784L10823S1O0.box = b := Option.some.inj (sourceP784L10823S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0014.rowP784L10823S1O0 p w inside
  · subst k
    have same : P784L10823S24O0.box = b := Option.some.inj (sourceP784L10823S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0014.rowP784L10823S24O0 p w inside
  · subst k
    have same : P784L10825S2O0.box = b := Option.some.inj (sourceP784L10825S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0014.rowP784L10825S2O0 p w inside
  · subst k
    have same : P784L10825S3O0.box = b := Option.some.inj (sourceP784L10825S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0014.rowP784L10825S3O0 p w inside
  · subst k
    have same : P784L10825S5O0.box = b := Option.some.inj (sourceP784L10825S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0014.rowP784L10825S5O0 p w inside
  · subst k
    have same : P784L10829S7O0.box = b := Option.some.inj (sourceP784L10829S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0014.rowP784L10829S7O0 p w inside
  · subst k
    have same : P784L10829S9O0.box = b := Option.some.inj (sourceP784L10829S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0014.rowP784L10829S9O0 p w inside
  · subst k
    have same : P784L10833S2O0.box = b := Option.some.inj (sourceP784L10833S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0014.rowP784L10833S2O0 p w inside
  · subst k
    have same : P784L10833S5O0.box = b := Option.some.inj (sourceP784L10833S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0014.rowP784L10833S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0014
