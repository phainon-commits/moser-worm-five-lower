import Cloud.Route.Crop.AppliedLinksPart0527Block0051
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0051
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,4346,20,0),P527L4346S20O0.box),((527,4346,27,0),P527L4346S27O0.box),((527,4346,28,0),P527L4346S28O0.box),((527,4350,0,0),P527L4350S0O0.box),((527,4350,1,0),P527L4350S1O0.box),((527,4350,2,0),P527L4350S2O0.box),((527,4350,3,0),P527L4350S3O0.box),((527,4350,4,0),P527L4350S4O0.box),((527,4350,5,0),P527L4350S5O0.box),((527,4350,6,0),P527L4350S6O0.box),((527,4356,0,0),P527L4356S0O0.box),((527,4356,1,0),P527L4356S1O0.box),((527,4356,2,0),P527L4356S2O0.box),((527,4356,3,0),P527L4356S3O0.box),((527,4381,0,0),P527L4381S0O0.box),((527,4384,0,0),P527L4384S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L4346S20O0 : source (527,4346,20,0) = some P527L4346S20O0.box := by decide +kernel
theorem sourceP527L4346S27O0 : source (527,4346,27,0) = some P527L4346S27O0.box := by decide +kernel
theorem sourceP527L4346S28O0 : source (527,4346,28,0) = some P527L4346S28O0.box := by decide +kernel
theorem sourceP527L4350S0O0 : source (527,4350,0,0) = some P527L4350S0O0.box := by decide +kernel
theorem sourceP527L4350S1O0 : source (527,4350,1,0) = some P527L4350S1O0.box := by decide +kernel
theorem sourceP527L4350S2O0 : source (527,4350,2,0) = some P527L4350S2O0.box := by decide +kernel
theorem sourceP527L4350S3O0 : source (527,4350,3,0) = some P527L4350S3O0.box := by decide +kernel
theorem sourceP527L4350S4O0 : source (527,4350,4,0) = some P527L4350S4O0.box := by decide +kernel
theorem sourceP527L4350S5O0 : source (527,4350,5,0) = some P527L4350S5O0.box := by decide +kernel
theorem sourceP527L4350S6O0 : source (527,4350,6,0) = some P527L4350S6O0.box := by decide +kernel
theorem sourceP527L4356S0O0 : source (527,4356,0,0) = some P527L4356S0O0.box := by decide +kernel
theorem sourceP527L4356S1O0 : source (527,4356,1,0) = some P527L4356S1O0.box := by decide +kernel
theorem sourceP527L4356S2O0 : source (527,4356,2,0) = some P527L4356S2O0.box := by decide +kernel
theorem sourceP527L4356S3O0 : source (527,4356,3,0) = some P527L4356S3O0.box := by decide +kernel
theorem sourceP527L4381S0O0 : source (527,4381,0,0) = some P527L4381S0O0.box := by decide +kernel
theorem sourceP527L4384S0O0 : source (527,4384,0,0) = some P527L4384S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,4346,20,0) ∨ k = (527,4346,27,0) ∨ k = (527,4346,28,0) ∨ k = (527,4350,0,0) ∨ k = (527,4350,1,0) ∨ k = (527,4350,2,0) ∨ k = (527,4350,3,0) ∨ k = (527,4350,4,0) ∨ k = (527,4350,5,0) ∨ k = (527,4350,6,0) ∨ k = (527,4356,0,0) ∨ k = (527,4356,1,0) ∨ k = (527,4356,2,0) ∨ k = (527,4356,3,0) ∨ k = (527,4381,0,0) ∨ k = (527,4384,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L4346S20O0.box = b := Option.some.inj (sourceP527L4346S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0051.rowP527L4346S20O0 p w inside
  · subst k
    have same : P527L4346S27O0.box = b := Option.some.inj (sourceP527L4346S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0051.rowP527L4346S27O0 p w inside
  · subst k
    have same : P527L4346S28O0.box = b := Option.some.inj (sourceP527L4346S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0051.rowP527L4346S28O0 p w inside
  · subst k
    have same : P527L4350S0O0.box = b := Option.some.inj (sourceP527L4350S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0051.rowP527L4350S0O0 p w inside
  · subst k
    have same : P527L4350S1O0.box = b := Option.some.inj (sourceP527L4350S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0051.rowP527L4350S1O0 p w inside
  · subst k
    have same : P527L4350S2O0.box = b := Option.some.inj (sourceP527L4350S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0051.rowP527L4350S2O0 p w inside
  · subst k
    have same : P527L4350S3O0.box = b := Option.some.inj (sourceP527L4350S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0051.rowP527L4350S3O0 p w inside
  · subst k
    have same : P527L4350S4O0.box = b := Option.some.inj (sourceP527L4350S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0051.rowP527L4350S4O0 p w inside
  · subst k
    have same : P527L4350S5O0.box = b := Option.some.inj (sourceP527L4350S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0051.rowP527L4350S5O0 p w inside
  · subst k
    have same : P527L4350S6O0.box = b := Option.some.inj (sourceP527L4350S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0051.rowP527L4350S6O0 p w inside
  · subst k
    have same : P527L4356S0O0.box = b := Option.some.inj (sourceP527L4356S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0051.rowP527L4356S0O0 p w inside
  · subst k
    have same : P527L4356S1O0.box = b := Option.some.inj (sourceP527L4356S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0051.rowP527L4356S1O0 p w inside
  · subst k
    have same : P527L4356S2O0.box = b := Option.some.inj (sourceP527L4356S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0051.rowP527L4356S2O0 p w inside
  · subst k
    have same : P527L4356S3O0.box = b := Option.some.inj (sourceP527L4356S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0051.rowP527L4356S3O0 p w inside
  · subst k
    have same : P527L4381S0O0.box = b := Option.some.inj (sourceP527L4381S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0051.rowP527L4381S0O0 p w inside
  · subst k
    have same : P527L4384S0O0.box = b := Option.some.inj (sourceP527L4384S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0051.rowP527L4384S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0051
