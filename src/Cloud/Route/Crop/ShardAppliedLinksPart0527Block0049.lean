import Cloud.Route.Crop.AppliedLinksPart0527Block0049
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0049
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,4280,3,0),P527L4280S3O0.box),((527,4298,3,0),P527L4298S3O0.box),((527,4298,4,0),P527L4298S4O0.box),((527,4301,0,0),P527L4301S0O0.box),((527,4301,1,0),P527L4301S1O0.box),((527,4301,2,0),P527L4301S2O0.box),((527,4306,0,0),P527L4306S0O0.box),((527,4306,1,0),P527L4306S1O0.box),((527,4306,2,0),P527L4306S2O0.box),((527,4306,3,0),P527L4306S3O0.box),((527,4306,4,0),P527L4306S4O0.box),((527,4306,5,0),P527L4306S5O0.box),((527,4306,6,0),P527L4306S6O0.box),((527,4306,7,0),P527L4306S7O0.box),((527,4306,15,0),P527L4306S15O0.box),((527,4306,20,0),P527L4306S20O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L4280S3O0 : source (527,4280,3,0) = some P527L4280S3O0.box := by decide +kernel
theorem sourceP527L4298S3O0 : source (527,4298,3,0) = some P527L4298S3O0.box := by decide +kernel
theorem sourceP527L4298S4O0 : source (527,4298,4,0) = some P527L4298S4O0.box := by decide +kernel
theorem sourceP527L4301S0O0 : source (527,4301,0,0) = some P527L4301S0O0.box := by decide +kernel
theorem sourceP527L4301S1O0 : source (527,4301,1,0) = some P527L4301S1O0.box := by decide +kernel
theorem sourceP527L4301S2O0 : source (527,4301,2,0) = some P527L4301S2O0.box := by decide +kernel
theorem sourceP527L4306S0O0 : source (527,4306,0,0) = some P527L4306S0O0.box := by decide +kernel
theorem sourceP527L4306S1O0 : source (527,4306,1,0) = some P527L4306S1O0.box := by decide +kernel
theorem sourceP527L4306S2O0 : source (527,4306,2,0) = some P527L4306S2O0.box := by decide +kernel
theorem sourceP527L4306S3O0 : source (527,4306,3,0) = some P527L4306S3O0.box := by decide +kernel
theorem sourceP527L4306S4O0 : source (527,4306,4,0) = some P527L4306S4O0.box := by decide +kernel
theorem sourceP527L4306S5O0 : source (527,4306,5,0) = some P527L4306S5O0.box := by decide +kernel
theorem sourceP527L4306S6O0 : source (527,4306,6,0) = some P527L4306S6O0.box := by decide +kernel
theorem sourceP527L4306S7O0 : source (527,4306,7,0) = some P527L4306S7O0.box := by decide +kernel
theorem sourceP527L4306S15O0 : source (527,4306,15,0) = some P527L4306S15O0.box := by decide +kernel
theorem sourceP527L4306S20O0 : source (527,4306,20,0) = some P527L4306S20O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,4280,3,0) ∨ k = (527,4298,3,0) ∨ k = (527,4298,4,0) ∨ k = (527,4301,0,0) ∨ k = (527,4301,1,0) ∨ k = (527,4301,2,0) ∨ k = (527,4306,0,0) ∨ k = (527,4306,1,0) ∨ k = (527,4306,2,0) ∨ k = (527,4306,3,0) ∨ k = (527,4306,4,0) ∨ k = (527,4306,5,0) ∨ k = (527,4306,6,0) ∨ k = (527,4306,7,0) ∨ k = (527,4306,15,0) ∨ k = (527,4306,20,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L4280S3O0.box = b := Option.some.inj (sourceP527L4280S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0049.rowP527L4280S3O0 p w inside
  · subst k
    have same : P527L4298S3O0.box = b := Option.some.inj (sourceP527L4298S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0049.rowP527L4298S3O0 p w inside
  · subst k
    have same : P527L4298S4O0.box = b := Option.some.inj (sourceP527L4298S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0049.rowP527L4298S4O0 p w inside
  · subst k
    have same : P527L4301S0O0.box = b := Option.some.inj (sourceP527L4301S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0049.rowP527L4301S0O0 p w inside
  · subst k
    have same : P527L4301S1O0.box = b := Option.some.inj (sourceP527L4301S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0049.rowP527L4301S1O0 p w inside
  · subst k
    have same : P527L4301S2O0.box = b := Option.some.inj (sourceP527L4301S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0049.rowP527L4301S2O0 p w inside
  · subst k
    have same : P527L4306S0O0.box = b := Option.some.inj (sourceP527L4306S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0049.rowP527L4306S0O0 p w inside
  · subst k
    have same : P527L4306S1O0.box = b := Option.some.inj (sourceP527L4306S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0049.rowP527L4306S1O0 p w inside
  · subst k
    have same : P527L4306S2O0.box = b := Option.some.inj (sourceP527L4306S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0049.rowP527L4306S2O0 p w inside
  · subst k
    have same : P527L4306S3O0.box = b := Option.some.inj (sourceP527L4306S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0049.rowP527L4306S3O0 p w inside
  · subst k
    have same : P527L4306S4O0.box = b := Option.some.inj (sourceP527L4306S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0049.rowP527L4306S4O0 p w inside
  · subst k
    have same : P527L4306S5O0.box = b := Option.some.inj (sourceP527L4306S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0049.rowP527L4306S5O0 p w inside
  · subst k
    have same : P527L4306S6O0.box = b := Option.some.inj (sourceP527L4306S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0049.rowP527L4306S6O0 p w inside
  · subst k
    have same : P527L4306S7O0.box = b := Option.some.inj (sourceP527L4306S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0049.rowP527L4306S7O0 p w inside
  · subst k
    have same : P527L4306S15O0.box = b := Option.some.inj (sourceP527L4306S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0049.rowP527L4306S15O0 p w inside
  · subst k
    have same : P527L4306S20O0.box = b := Option.some.inj (sourceP527L4306S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0049.rowP527L4306S20O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0049
