import Cloud.Route.Crop.AppliedLinksPart0527Block0028
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0028
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,2459,1,0),P527L2459S1O0.box),((527,2459,3,0),P527L2459S3O0.box),((527,2459,4,0),P527L2459S4O0.box),((527,2459,7,0),P527L2459S7O0.box),((527,2459,8,0),P527L2459S8O0.box),((527,2467,3,0),P527L2467S3O0.box),((527,2467,5,0),P527L2467S5O0.box),((527,2467,8,0),P527L2467S8O0.box),((527,2467,11,0),P527L2467S11O0.box),((527,2467,17,0),P527L2467S17O0.box),((527,2467,18,0),P527L2467S18O0.box),((527,2472,0,0),P527L2472S0O0.box),((527,2472,1,0),P527L2472S1O0.box),((527,2472,2,0),P527L2472S2O0.box),((527,2474,0,0),P527L2474S0O0.box),((527,2474,1,0),P527L2474S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L2459S1O0 : source (527,2459,1,0) = some P527L2459S1O0.box := by decide +kernel
theorem sourceP527L2459S3O0 : source (527,2459,3,0) = some P527L2459S3O0.box := by decide +kernel
theorem sourceP527L2459S4O0 : source (527,2459,4,0) = some P527L2459S4O0.box := by decide +kernel
theorem sourceP527L2459S7O0 : source (527,2459,7,0) = some P527L2459S7O0.box := by decide +kernel
theorem sourceP527L2459S8O0 : source (527,2459,8,0) = some P527L2459S8O0.box := by decide +kernel
theorem sourceP527L2467S3O0 : source (527,2467,3,0) = some P527L2467S3O0.box := by decide +kernel
theorem sourceP527L2467S5O0 : source (527,2467,5,0) = some P527L2467S5O0.box := by decide +kernel
theorem sourceP527L2467S8O0 : source (527,2467,8,0) = some P527L2467S8O0.box := by decide +kernel
theorem sourceP527L2467S11O0 : source (527,2467,11,0) = some P527L2467S11O0.box := by decide +kernel
theorem sourceP527L2467S17O0 : source (527,2467,17,0) = some P527L2467S17O0.box := by decide +kernel
theorem sourceP527L2467S18O0 : source (527,2467,18,0) = some P527L2467S18O0.box := by decide +kernel
theorem sourceP527L2472S0O0 : source (527,2472,0,0) = some P527L2472S0O0.box := by decide +kernel
theorem sourceP527L2472S1O0 : source (527,2472,1,0) = some P527L2472S1O0.box := by decide +kernel
theorem sourceP527L2472S2O0 : source (527,2472,2,0) = some P527L2472S2O0.box := by decide +kernel
theorem sourceP527L2474S0O0 : source (527,2474,0,0) = some P527L2474S0O0.box := by decide +kernel
theorem sourceP527L2474S1O0 : source (527,2474,1,0) = some P527L2474S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,2459,1,0) ∨ k = (527,2459,3,0) ∨ k = (527,2459,4,0) ∨ k = (527,2459,7,0) ∨ k = (527,2459,8,0) ∨ k = (527,2467,3,0) ∨ k = (527,2467,5,0) ∨ k = (527,2467,8,0) ∨ k = (527,2467,11,0) ∨ k = (527,2467,17,0) ∨ k = (527,2467,18,0) ∨ k = (527,2472,0,0) ∨ k = (527,2472,1,0) ∨ k = (527,2472,2,0) ∨ k = (527,2474,0,0) ∨ k = (527,2474,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L2459S1O0.box = b := Option.some.inj (sourceP527L2459S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0028.rowP527L2459S1O0 p w inside
  · subst k
    have same : P527L2459S3O0.box = b := Option.some.inj (sourceP527L2459S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0028.rowP527L2459S3O0 p w inside
  · subst k
    have same : P527L2459S4O0.box = b := Option.some.inj (sourceP527L2459S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0028.rowP527L2459S4O0 p w inside
  · subst k
    have same : P527L2459S7O0.box = b := Option.some.inj (sourceP527L2459S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0028.rowP527L2459S7O0 p w inside
  · subst k
    have same : P527L2459S8O0.box = b := Option.some.inj (sourceP527L2459S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0028.rowP527L2459S8O0 p w inside
  · subst k
    have same : P527L2467S3O0.box = b := Option.some.inj (sourceP527L2467S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0028.rowP527L2467S3O0 p w inside
  · subst k
    have same : P527L2467S5O0.box = b := Option.some.inj (sourceP527L2467S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0028.rowP527L2467S5O0 p w inside
  · subst k
    have same : P527L2467S8O0.box = b := Option.some.inj (sourceP527L2467S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0028.rowP527L2467S8O0 p w inside
  · subst k
    have same : P527L2467S11O0.box = b := Option.some.inj (sourceP527L2467S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0028.rowP527L2467S11O0 p w inside
  · subst k
    have same : P527L2467S17O0.box = b := Option.some.inj (sourceP527L2467S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0028.rowP527L2467S17O0 p w inside
  · subst k
    have same : P527L2467S18O0.box = b := Option.some.inj (sourceP527L2467S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0028.rowP527L2467S18O0 p w inside
  · subst k
    have same : P527L2472S0O0.box = b := Option.some.inj (sourceP527L2472S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0028.rowP527L2472S0O0 p w inside
  · subst k
    have same : P527L2472S1O0.box = b := Option.some.inj (sourceP527L2472S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0028.rowP527L2472S1O0 p w inside
  · subst k
    have same : P527L2472S2O0.box = b := Option.some.inj (sourceP527L2472S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0028.rowP527L2472S2O0 p w inside
  · subst k
    have same : P527L2474S0O0.box = b := Option.some.inj (sourceP527L2474S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0028.rowP527L2474S0O0 p w inside
  · subst k
    have same : P527L2474S1O0.box = b := Option.some.inj (sourceP527L2474S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0028.rowP527L2474S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0028
