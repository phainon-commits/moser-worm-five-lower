import Cloud.Route.Crop.AppliedLinksPart0527Block0012
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,829,1,0),P527L829S1O0.box),((527,829,2,0),P527L829S2O0.box),((527,829,5,0),P527L829S5O0.box),((527,829,6,0),P527L829S6O0.box),((527,829,7,0),P527L829S7O0.box),((527,829,8,0),P527L829S8O0.box),((527,829,11,0),P527L829S11O0.box),((527,829,12,0),P527L829S12O0.box),((527,966,0,0),P527L966S0O0.box),((527,966,1,0),P527L966S1O0.box),((527,971,1,0),P527L971S1O0.box),((527,971,2,0),P527L971S2O0.box),((527,971,3,0),P527L971S3O0.box),((527,976,0,0),P527L976S0O0.box),((527,1211,0,0),P527L1211S0O0.box),((527,1211,1,0),P527L1211S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L829S1O0 : source (527,829,1,0) = some P527L829S1O0.box := by decide +kernel
theorem sourceP527L829S2O0 : source (527,829,2,0) = some P527L829S2O0.box := by decide +kernel
theorem sourceP527L829S5O0 : source (527,829,5,0) = some P527L829S5O0.box := by decide +kernel
theorem sourceP527L829S6O0 : source (527,829,6,0) = some P527L829S6O0.box := by decide +kernel
theorem sourceP527L829S7O0 : source (527,829,7,0) = some P527L829S7O0.box := by decide +kernel
theorem sourceP527L829S8O0 : source (527,829,8,0) = some P527L829S8O0.box := by decide +kernel
theorem sourceP527L829S11O0 : source (527,829,11,0) = some P527L829S11O0.box := by decide +kernel
theorem sourceP527L829S12O0 : source (527,829,12,0) = some P527L829S12O0.box := by decide +kernel
theorem sourceP527L966S0O0 : source (527,966,0,0) = some P527L966S0O0.box := by decide +kernel
theorem sourceP527L966S1O0 : source (527,966,1,0) = some P527L966S1O0.box := by decide +kernel
theorem sourceP527L971S1O0 : source (527,971,1,0) = some P527L971S1O0.box := by decide +kernel
theorem sourceP527L971S2O0 : source (527,971,2,0) = some P527L971S2O0.box := by decide +kernel
theorem sourceP527L971S3O0 : source (527,971,3,0) = some P527L971S3O0.box := by decide +kernel
theorem sourceP527L976S0O0 : source (527,976,0,0) = some P527L976S0O0.box := by decide +kernel
theorem sourceP527L1211S0O0 : source (527,1211,0,0) = some P527L1211S0O0.box := by decide +kernel
theorem sourceP527L1211S1O0 : source (527,1211,1,0) = some P527L1211S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,829,1,0) ∨ k = (527,829,2,0) ∨ k = (527,829,5,0) ∨ k = (527,829,6,0) ∨ k = (527,829,7,0) ∨ k = (527,829,8,0) ∨ k = (527,829,11,0) ∨ k = (527,829,12,0) ∨ k = (527,966,0,0) ∨ k = (527,966,1,0) ∨ k = (527,971,1,0) ∨ k = (527,971,2,0) ∨ k = (527,971,3,0) ∨ k = (527,976,0,0) ∨ k = (527,1211,0,0) ∨ k = (527,1211,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L829S1O0.box = b := Option.some.inj (sourceP527L829S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0012.rowP527L829S1O0 p w inside
  · subst k
    have same : P527L829S2O0.box = b := Option.some.inj (sourceP527L829S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0012.rowP527L829S2O0 p w inside
  · subst k
    have same : P527L829S5O0.box = b := Option.some.inj (sourceP527L829S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0012.rowP527L829S5O0 p w inside
  · subst k
    have same : P527L829S6O0.box = b := Option.some.inj (sourceP527L829S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0012.rowP527L829S6O0 p w inside
  · subst k
    have same : P527L829S7O0.box = b := Option.some.inj (sourceP527L829S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0012.rowP527L829S7O0 p w inside
  · subst k
    have same : P527L829S8O0.box = b := Option.some.inj (sourceP527L829S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0012.rowP527L829S8O0 p w inside
  · subst k
    have same : P527L829S11O0.box = b := Option.some.inj (sourceP527L829S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0012.rowP527L829S11O0 p w inside
  · subst k
    have same : P527L829S12O0.box = b := Option.some.inj (sourceP527L829S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0012.rowP527L829S12O0 p w inside
  · subst k
    have same : P527L966S0O0.box = b := Option.some.inj (sourceP527L966S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0012.rowP527L966S0O0 p w inside
  · subst k
    have same : P527L966S1O0.box = b := Option.some.inj (sourceP527L966S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0012.rowP527L966S1O0 p w inside
  · subst k
    have same : P527L971S1O0.box = b := Option.some.inj (sourceP527L971S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0012.rowP527L971S1O0 p w inside
  · subst k
    have same : P527L971S2O0.box = b := Option.some.inj (sourceP527L971S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0012.rowP527L971S2O0 p w inside
  · subst k
    have same : P527L971S3O0.box = b := Option.some.inj (sourceP527L971S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0012.rowP527L971S3O0 p w inside
  · subst k
    have same : P527L976S0O0.box = b := Option.some.inj (sourceP527L976S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0012.rowP527L976S0O0 p w inside
  · subst k
    have same : P527L1211S0O0.box = b := Option.some.inj (sourceP527L1211S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0012.rowP527L1211S0O0 p w inside
  · subst k
    have same : P527L1211S1O0.box = b := Option.some.inj (sourceP527L1211S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0012.rowP527L1211S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0012
