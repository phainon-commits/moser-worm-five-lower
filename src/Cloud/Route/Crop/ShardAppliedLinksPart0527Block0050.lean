import Cloud.Route.Crop.AppliedLinksPart0527Block0050
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0050
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,4306,23,0),P527L4306S23O0.box),((527,4317,0,0),P527L4317S0O0.box),((527,4317,1,0),P527L4317S1O0.box),((527,4317,2,0),P527L4317S2O0.box),((527,4317,3,0),P527L4317S3O0.box),((527,4346,0,0),P527L4346S0O0.box),((527,4346,1,0),P527L4346S1O0.box),((527,4346,2,0),P527L4346S2O0.box),((527,4346,3,0),P527L4346S3O0.box),((527,4346,4,0),P527L4346S4O0.box),((527,4346,5,0),P527L4346S5O0.box),((527,4346,9,0),P527L4346S9O0.box),((527,4346,10,0),P527L4346S10O0.box),((527,4346,17,0),P527L4346S17O0.box),((527,4346,18,0),P527L4346S18O0.box),((527,4346,19,0),P527L4346S19O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L4306S23O0 : source (527,4306,23,0) = some P527L4306S23O0.box := by decide +kernel
theorem sourceP527L4317S0O0 : source (527,4317,0,0) = some P527L4317S0O0.box := by decide +kernel
theorem sourceP527L4317S1O0 : source (527,4317,1,0) = some P527L4317S1O0.box := by decide +kernel
theorem sourceP527L4317S2O0 : source (527,4317,2,0) = some P527L4317S2O0.box := by decide +kernel
theorem sourceP527L4317S3O0 : source (527,4317,3,0) = some P527L4317S3O0.box := by decide +kernel
theorem sourceP527L4346S0O0 : source (527,4346,0,0) = some P527L4346S0O0.box := by decide +kernel
theorem sourceP527L4346S1O0 : source (527,4346,1,0) = some P527L4346S1O0.box := by decide +kernel
theorem sourceP527L4346S2O0 : source (527,4346,2,0) = some P527L4346S2O0.box := by decide +kernel
theorem sourceP527L4346S3O0 : source (527,4346,3,0) = some P527L4346S3O0.box := by decide +kernel
theorem sourceP527L4346S4O0 : source (527,4346,4,0) = some P527L4346S4O0.box := by decide +kernel
theorem sourceP527L4346S5O0 : source (527,4346,5,0) = some P527L4346S5O0.box := by decide +kernel
theorem sourceP527L4346S9O0 : source (527,4346,9,0) = some P527L4346S9O0.box := by decide +kernel
theorem sourceP527L4346S10O0 : source (527,4346,10,0) = some P527L4346S10O0.box := by decide +kernel
theorem sourceP527L4346S17O0 : source (527,4346,17,0) = some P527L4346S17O0.box := by decide +kernel
theorem sourceP527L4346S18O0 : source (527,4346,18,0) = some P527L4346S18O0.box := by decide +kernel
theorem sourceP527L4346S19O0 : source (527,4346,19,0) = some P527L4346S19O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,4306,23,0) ∨ k = (527,4317,0,0) ∨ k = (527,4317,1,0) ∨ k = (527,4317,2,0) ∨ k = (527,4317,3,0) ∨ k = (527,4346,0,0) ∨ k = (527,4346,1,0) ∨ k = (527,4346,2,0) ∨ k = (527,4346,3,0) ∨ k = (527,4346,4,0) ∨ k = (527,4346,5,0) ∨ k = (527,4346,9,0) ∨ k = (527,4346,10,0) ∨ k = (527,4346,17,0) ∨ k = (527,4346,18,0) ∨ k = (527,4346,19,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L4306S23O0.box = b := Option.some.inj (sourceP527L4306S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0050.rowP527L4306S23O0 p w inside
  · subst k
    have same : P527L4317S0O0.box = b := Option.some.inj (sourceP527L4317S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0050.rowP527L4317S0O0 p w inside
  · subst k
    have same : P527L4317S1O0.box = b := Option.some.inj (sourceP527L4317S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0050.rowP527L4317S1O0 p w inside
  · subst k
    have same : P527L4317S2O0.box = b := Option.some.inj (sourceP527L4317S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0050.rowP527L4317S2O0 p w inside
  · subst k
    have same : P527L4317S3O0.box = b := Option.some.inj (sourceP527L4317S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0050.rowP527L4317S3O0 p w inside
  · subst k
    have same : P527L4346S0O0.box = b := Option.some.inj (sourceP527L4346S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0050.rowP527L4346S0O0 p w inside
  · subst k
    have same : P527L4346S1O0.box = b := Option.some.inj (sourceP527L4346S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0050.rowP527L4346S1O0 p w inside
  · subst k
    have same : P527L4346S2O0.box = b := Option.some.inj (sourceP527L4346S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0050.rowP527L4346S2O0 p w inside
  · subst k
    have same : P527L4346S3O0.box = b := Option.some.inj (sourceP527L4346S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0050.rowP527L4346S3O0 p w inside
  · subst k
    have same : P527L4346S4O0.box = b := Option.some.inj (sourceP527L4346S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0050.rowP527L4346S4O0 p w inside
  · subst k
    have same : P527L4346S5O0.box = b := Option.some.inj (sourceP527L4346S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0050.rowP527L4346S5O0 p w inside
  · subst k
    have same : P527L4346S9O0.box = b := Option.some.inj (sourceP527L4346S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0050.rowP527L4346S9O0 p w inside
  · subst k
    have same : P527L4346S10O0.box = b := Option.some.inj (sourceP527L4346S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0050.rowP527L4346S10O0 p w inside
  · subst k
    have same : P527L4346S17O0.box = b := Option.some.inj (sourceP527L4346S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0050.rowP527L4346S17O0 p w inside
  · subst k
    have same : P527L4346S18O0.box = b := Option.some.inj (sourceP527L4346S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0050.rowP527L4346S18O0 p w inside
  · subst k
    have same : P527L4346S19O0.box = b := Option.some.inj (sourceP527L4346S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0050.rowP527L4346S19O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0050
