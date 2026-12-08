import Cloud.Route.Crop.AppliedLinksPart0527Block0032
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0032
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,2525,3,0),P527L2525S3O0.box),((527,2525,8,0),P527L2525S8O0.box),((527,2525,10,0),P527L2525S10O0.box),((527,2525,14,0),P527L2525S14O0.box),((527,2527,3,0),P527L2527S3O0.box),((527,2554,0,0),P527L2554S0O0.box),((527,2554,1,0),P527L2554S1O0.box),((527,2554,3,0),P527L2554S3O0.box),((527,2554,6,0),P527L2554S6O0.box),((527,2554,9,0),P527L2554S9O0.box),((527,2554,10,0),P527L2554S10O0.box),((527,2554,12,0),P527L2554S12O0.box),((527,2554,16,0),P527L2554S16O0.box),((527,2554,17,0),P527L2554S17O0.box),((527,2554,19,0),P527L2554S19O0.box),((527,2554,20,0),P527L2554S20O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L2525S3O0 : source (527,2525,3,0) = some P527L2525S3O0.box := by decide +kernel
theorem sourceP527L2525S8O0 : source (527,2525,8,0) = some P527L2525S8O0.box := by decide +kernel
theorem sourceP527L2525S10O0 : source (527,2525,10,0) = some P527L2525S10O0.box := by decide +kernel
theorem sourceP527L2525S14O0 : source (527,2525,14,0) = some P527L2525S14O0.box := by decide +kernel
theorem sourceP527L2527S3O0 : source (527,2527,3,0) = some P527L2527S3O0.box := by decide +kernel
theorem sourceP527L2554S0O0 : source (527,2554,0,0) = some P527L2554S0O0.box := by decide +kernel
theorem sourceP527L2554S1O0 : source (527,2554,1,0) = some P527L2554S1O0.box := by decide +kernel
theorem sourceP527L2554S3O0 : source (527,2554,3,0) = some P527L2554S3O0.box := by decide +kernel
theorem sourceP527L2554S6O0 : source (527,2554,6,0) = some P527L2554S6O0.box := by decide +kernel
theorem sourceP527L2554S9O0 : source (527,2554,9,0) = some P527L2554S9O0.box := by decide +kernel
theorem sourceP527L2554S10O0 : source (527,2554,10,0) = some P527L2554S10O0.box := by decide +kernel
theorem sourceP527L2554S12O0 : source (527,2554,12,0) = some P527L2554S12O0.box := by decide +kernel
theorem sourceP527L2554S16O0 : source (527,2554,16,0) = some P527L2554S16O0.box := by decide +kernel
theorem sourceP527L2554S17O0 : source (527,2554,17,0) = some P527L2554S17O0.box := by decide +kernel
theorem sourceP527L2554S19O0 : source (527,2554,19,0) = some P527L2554S19O0.box := by decide +kernel
theorem sourceP527L2554S20O0 : source (527,2554,20,0) = some P527L2554S20O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,2525,3,0) ∨ k = (527,2525,8,0) ∨ k = (527,2525,10,0) ∨ k = (527,2525,14,0) ∨ k = (527,2527,3,0) ∨ k = (527,2554,0,0) ∨ k = (527,2554,1,0) ∨ k = (527,2554,3,0) ∨ k = (527,2554,6,0) ∨ k = (527,2554,9,0) ∨ k = (527,2554,10,0) ∨ k = (527,2554,12,0) ∨ k = (527,2554,16,0) ∨ k = (527,2554,17,0) ∨ k = (527,2554,19,0) ∨ k = (527,2554,20,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L2525S3O0.box = b := Option.some.inj (sourceP527L2525S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0032.rowP527L2525S3O0 p w inside
  · subst k
    have same : P527L2525S8O0.box = b := Option.some.inj (sourceP527L2525S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0032.rowP527L2525S8O0 p w inside
  · subst k
    have same : P527L2525S10O0.box = b := Option.some.inj (sourceP527L2525S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0032.rowP527L2525S10O0 p w inside
  · subst k
    have same : P527L2525S14O0.box = b := Option.some.inj (sourceP527L2525S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0032.rowP527L2525S14O0 p w inside
  · subst k
    have same : P527L2527S3O0.box = b := Option.some.inj (sourceP527L2527S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0032.rowP527L2527S3O0 p w inside
  · subst k
    have same : P527L2554S0O0.box = b := Option.some.inj (sourceP527L2554S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0032.rowP527L2554S0O0 p w inside
  · subst k
    have same : P527L2554S1O0.box = b := Option.some.inj (sourceP527L2554S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0032.rowP527L2554S1O0 p w inside
  · subst k
    have same : P527L2554S3O0.box = b := Option.some.inj (sourceP527L2554S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0032.rowP527L2554S3O0 p w inside
  · subst k
    have same : P527L2554S6O0.box = b := Option.some.inj (sourceP527L2554S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0032.rowP527L2554S6O0 p w inside
  · subst k
    have same : P527L2554S9O0.box = b := Option.some.inj (sourceP527L2554S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0032.rowP527L2554S9O0 p w inside
  · subst k
    have same : P527L2554S10O0.box = b := Option.some.inj (sourceP527L2554S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0032.rowP527L2554S10O0 p w inside
  · subst k
    have same : P527L2554S12O0.box = b := Option.some.inj (sourceP527L2554S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0032.rowP527L2554S12O0 p w inside
  · subst k
    have same : P527L2554S16O0.box = b := Option.some.inj (sourceP527L2554S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0032.rowP527L2554S16O0 p w inside
  · subst k
    have same : P527L2554S17O0.box = b := Option.some.inj (sourceP527L2554S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0032.rowP527L2554S17O0 p w inside
  · subst k
    have same : P527L2554S19O0.box = b := Option.some.inj (sourceP527L2554S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0032.rowP527L2554S19O0 p w inside
  · subst k
    have same : P527L2554S20O0.box = b := Option.some.inj (sourceP527L2554S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0032.rowP527L2554S20O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0032
