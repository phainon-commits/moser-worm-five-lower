import Cloud.Route.Crop.AppliedLinksPart0768Block0170
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0170
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,28447,8,0),P768L28447S8O0.box),((768,28448,10,0),P768L28448S10O0.box),((768,28448,11,0),P768L28448S11O0.box),((768,28448,13,0),P768L28448S13O0.box),((768,28448,18,0),P768L28448S18O0.box),((768,28448,19,0),P768L28448S19O0.box),((768,28450,7,0),P768L28450S7O0.box),((768,28451,7,0),P768L28451S7O0.box),((768,28455,1,0),P768L28455S1O0.box),((768,28455,4,0),P768L28455S4O0.box),((768,28455,5,0),P768L28455S5O0.box),((768,28455,6,0),P768L28455S6O0.box),((768,28455,7,0),P768L28455S7O0.box),((768,28457,2,0),P768L28457S2O0.box),((768,28457,11,0),P768L28457S11O0.box),((768,28457,12,0),P768L28457S12O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L28447S8O0 : source (768,28447,8,0) = some P768L28447S8O0.box := by decide +kernel
theorem sourceP768L28448S10O0 : source (768,28448,10,0) = some P768L28448S10O0.box := by decide +kernel
theorem sourceP768L28448S11O0 : source (768,28448,11,0) = some P768L28448S11O0.box := by decide +kernel
theorem sourceP768L28448S13O0 : source (768,28448,13,0) = some P768L28448S13O0.box := by decide +kernel
theorem sourceP768L28448S18O0 : source (768,28448,18,0) = some P768L28448S18O0.box := by decide +kernel
theorem sourceP768L28448S19O0 : source (768,28448,19,0) = some P768L28448S19O0.box := by decide +kernel
theorem sourceP768L28450S7O0 : source (768,28450,7,0) = some P768L28450S7O0.box := by decide +kernel
theorem sourceP768L28451S7O0 : source (768,28451,7,0) = some P768L28451S7O0.box := by decide +kernel
theorem sourceP768L28455S1O0 : source (768,28455,1,0) = some P768L28455S1O0.box := by decide +kernel
theorem sourceP768L28455S4O0 : source (768,28455,4,0) = some P768L28455S4O0.box := by decide +kernel
theorem sourceP768L28455S5O0 : source (768,28455,5,0) = some P768L28455S5O0.box := by decide +kernel
theorem sourceP768L28455S6O0 : source (768,28455,6,0) = some P768L28455S6O0.box := by decide +kernel
theorem sourceP768L28455S7O0 : source (768,28455,7,0) = some P768L28455S7O0.box := by decide +kernel
theorem sourceP768L28457S2O0 : source (768,28457,2,0) = some P768L28457S2O0.box := by decide +kernel
theorem sourceP768L28457S11O0 : source (768,28457,11,0) = some P768L28457S11O0.box := by decide +kernel
theorem sourceP768L28457S12O0 : source (768,28457,12,0) = some P768L28457S12O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,28447,8,0) ∨ k = (768,28448,10,0) ∨ k = (768,28448,11,0) ∨ k = (768,28448,13,0) ∨ k = (768,28448,18,0) ∨ k = (768,28448,19,0) ∨ k = (768,28450,7,0) ∨ k = (768,28451,7,0) ∨ k = (768,28455,1,0) ∨ k = (768,28455,4,0) ∨ k = (768,28455,5,0) ∨ k = (768,28455,6,0) ∨ k = (768,28455,7,0) ∨ k = (768,28457,2,0) ∨ k = (768,28457,11,0) ∨ k = (768,28457,12,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L28447S8O0.box = b := Option.some.inj (sourceP768L28447S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0170.rowP768L28447S8O0 p w inside
  · subst k
    have same : P768L28448S10O0.box = b := Option.some.inj (sourceP768L28448S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0170.rowP768L28448S10O0 p w inside
  · subst k
    have same : P768L28448S11O0.box = b := Option.some.inj (sourceP768L28448S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0170.rowP768L28448S11O0 p w inside
  · subst k
    have same : P768L28448S13O0.box = b := Option.some.inj (sourceP768L28448S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0170.rowP768L28448S13O0 p w inside
  · subst k
    have same : P768L28448S18O0.box = b := Option.some.inj (sourceP768L28448S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0170.rowP768L28448S18O0 p w inside
  · subst k
    have same : P768L28448S19O0.box = b := Option.some.inj (sourceP768L28448S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0170.rowP768L28448S19O0 p w inside
  · subst k
    have same : P768L28450S7O0.box = b := Option.some.inj (sourceP768L28450S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0170.rowP768L28450S7O0 p w inside
  · subst k
    have same : P768L28451S7O0.box = b := Option.some.inj (sourceP768L28451S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0170.rowP768L28451S7O0 p w inside
  · subst k
    have same : P768L28455S1O0.box = b := Option.some.inj (sourceP768L28455S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0170.rowP768L28455S1O0 p w inside
  · subst k
    have same : P768L28455S4O0.box = b := Option.some.inj (sourceP768L28455S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0170.rowP768L28455S4O0 p w inside
  · subst k
    have same : P768L28455S5O0.box = b := Option.some.inj (sourceP768L28455S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0170.rowP768L28455S5O0 p w inside
  · subst k
    have same : P768L28455S6O0.box = b := Option.some.inj (sourceP768L28455S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0170.rowP768L28455S6O0 p w inside
  · subst k
    have same : P768L28455S7O0.box = b := Option.some.inj (sourceP768L28455S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0170.rowP768L28455S7O0 p w inside
  · subst k
    have same : P768L28457S2O0.box = b := Option.some.inj (sourceP768L28457S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0170.rowP768L28457S2O0 p w inside
  · subst k
    have same : P768L28457S11O0.box = b := Option.some.inj (sourceP768L28457S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0170.rowP768L28457S11O0 p w inside
  · subst k
    have same : P768L28457S12O0.box = b := Option.some.inj (sourceP768L28457S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0170.rowP768L28457S12O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0170
