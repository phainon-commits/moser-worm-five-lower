import Cloud.Route.Crop.AppliedLinksPart0527Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,598,0,0),P527L598S0O0.box),((527,598,1,0),P527L598S1O0.box),((527,598,2,0),P527L598S2O0.box),((527,598,3,0),P527L598S3O0.box),((527,598,8,0),P527L598S8O0.box),((527,600,0,0),P527L600S0O0.box),((527,600,6,0),P527L600S6O0.box),((527,608,2,0),P527L608S2O0.box),((527,615,0,0),P527L615S0O0.box),((527,615,1,0),P527L615S1O0.box),((527,615,2,0),P527L615S2O0.box),((527,620,0,0),P527L620S0O0.box),((527,620,1,0),P527L620S1O0.box),((527,620,4,0),P527L620S4O0.box),((527,620,5,0),P527L620S5O0.box),((527,620,6,0),P527L620S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L598S0O0 : source (527,598,0,0) = some P527L598S0O0.box := by decide +kernel
theorem sourceP527L598S1O0 : source (527,598,1,0) = some P527L598S1O0.box := by decide +kernel
theorem sourceP527L598S2O0 : source (527,598,2,0) = some P527L598S2O0.box := by decide +kernel
theorem sourceP527L598S3O0 : source (527,598,3,0) = some P527L598S3O0.box := by decide +kernel
theorem sourceP527L598S8O0 : source (527,598,8,0) = some P527L598S8O0.box := by decide +kernel
theorem sourceP527L600S0O0 : source (527,600,0,0) = some P527L600S0O0.box := by decide +kernel
theorem sourceP527L600S6O0 : source (527,600,6,0) = some P527L600S6O0.box := by decide +kernel
theorem sourceP527L608S2O0 : source (527,608,2,0) = some P527L608S2O0.box := by decide +kernel
theorem sourceP527L615S0O0 : source (527,615,0,0) = some P527L615S0O0.box := by decide +kernel
theorem sourceP527L615S1O0 : source (527,615,1,0) = some P527L615S1O0.box := by decide +kernel
theorem sourceP527L615S2O0 : source (527,615,2,0) = some P527L615S2O0.box := by decide +kernel
theorem sourceP527L620S0O0 : source (527,620,0,0) = some P527L620S0O0.box := by decide +kernel
theorem sourceP527L620S1O0 : source (527,620,1,0) = some P527L620S1O0.box := by decide +kernel
theorem sourceP527L620S4O0 : source (527,620,4,0) = some P527L620S4O0.box := by decide +kernel
theorem sourceP527L620S5O0 : source (527,620,5,0) = some P527L620S5O0.box := by decide +kernel
theorem sourceP527L620S6O0 : source (527,620,6,0) = some P527L620S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,598,0,0) ∨ k = (527,598,1,0) ∨ k = (527,598,2,0) ∨ k = (527,598,3,0) ∨ k = (527,598,8,0) ∨ k = (527,600,0,0) ∨ k = (527,600,6,0) ∨ k = (527,608,2,0) ∨ k = (527,615,0,0) ∨ k = (527,615,1,0) ∨ k = (527,615,2,0) ∨ k = (527,620,0,0) ∨ k = (527,620,1,0) ∨ k = (527,620,4,0) ∨ k = (527,620,5,0) ∨ k = (527,620,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L598S0O0.box = b := Option.some.inj (sourceP527L598S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0007.rowP527L598S0O0 p w inside
  · subst k
    have same : P527L598S1O0.box = b := Option.some.inj (sourceP527L598S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0007.rowP527L598S1O0 p w inside
  · subst k
    have same : P527L598S2O0.box = b := Option.some.inj (sourceP527L598S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0007.rowP527L598S2O0 p w inside
  · subst k
    have same : P527L598S3O0.box = b := Option.some.inj (sourceP527L598S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0007.rowP527L598S3O0 p w inside
  · subst k
    have same : P527L598S8O0.box = b := Option.some.inj (sourceP527L598S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0007.rowP527L598S8O0 p w inside
  · subst k
    have same : P527L600S0O0.box = b := Option.some.inj (sourceP527L600S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0007.rowP527L600S0O0 p w inside
  · subst k
    have same : P527L600S6O0.box = b := Option.some.inj (sourceP527L600S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0007.rowP527L600S6O0 p w inside
  · subst k
    have same : P527L608S2O0.box = b := Option.some.inj (sourceP527L608S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0007.rowP527L608S2O0 p w inside
  · subst k
    have same : P527L615S0O0.box = b := Option.some.inj (sourceP527L615S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0007.rowP527L615S0O0 p w inside
  · subst k
    have same : P527L615S1O0.box = b := Option.some.inj (sourceP527L615S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0007.rowP527L615S1O0 p w inside
  · subst k
    have same : P527L615S2O0.box = b := Option.some.inj (sourceP527L615S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0007.rowP527L615S2O0 p w inside
  · subst k
    have same : P527L620S0O0.box = b := Option.some.inj (sourceP527L620S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0007.rowP527L620S0O0 p w inside
  · subst k
    have same : P527L620S1O0.box = b := Option.some.inj (sourceP527L620S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0007.rowP527L620S1O0 p w inside
  · subst k
    have same : P527L620S4O0.box = b := Option.some.inj (sourceP527L620S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0007.rowP527L620S4O0 p w inside
  · subst k
    have same : P527L620S5O0.box = b := Option.some.inj (sourceP527L620S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0007.rowP527L620S5O0 p w inside
  · subst k
    have same : P527L620S6O0.box = b := Option.some.inj (sourceP527L620S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0007.rowP527L620S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0007
