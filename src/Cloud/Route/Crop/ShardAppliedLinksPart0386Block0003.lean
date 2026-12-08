import Cloud.Route.Crop.AppliedLinksPart0386Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0386Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((386,1231,11,0),P386L1231S11O0.box),((386,1231,12,0),P386L1231S12O0.box),((386,1231,13,0),P386L1231S13O0.box),((386,1231,14,0),P386L1231S14O0.box),((386,1231,15,0),P386L1231S15O0.box),((386,1231,16,0),P386L1231S16O0.box),((386,1231,17,0),P386L1231S17O0.box),((386,1231,18,0),P386L1231S18O0.box),((386,1236,0,0),P386L1236S0O0.box),((386,1236,1,0),P386L1236S1O0.box),((386,1239,0,0),P386L1239S0O0.box),((386,1239,1,0),P386L1239S1O0.box),((386,1317,4,0),P386L1317S4O0.box),((386,1317,5,0),P386L1317S5O0.box),((386,1317,6,0),P386L1317S6O0.box),((386,1317,7,0),P386L1317S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP386L1231S11O0 : source (386,1231,11,0) = some P386L1231S11O0.box := by decide +kernel
theorem sourceP386L1231S12O0 : source (386,1231,12,0) = some P386L1231S12O0.box := by decide +kernel
theorem sourceP386L1231S13O0 : source (386,1231,13,0) = some P386L1231S13O0.box := by decide +kernel
theorem sourceP386L1231S14O0 : source (386,1231,14,0) = some P386L1231S14O0.box := by decide +kernel
theorem sourceP386L1231S15O0 : source (386,1231,15,0) = some P386L1231S15O0.box := by decide +kernel
theorem sourceP386L1231S16O0 : source (386,1231,16,0) = some P386L1231S16O0.box := by decide +kernel
theorem sourceP386L1231S17O0 : source (386,1231,17,0) = some P386L1231S17O0.box := by decide +kernel
theorem sourceP386L1231S18O0 : source (386,1231,18,0) = some P386L1231S18O0.box := by decide +kernel
theorem sourceP386L1236S0O0 : source (386,1236,0,0) = some P386L1236S0O0.box := by decide +kernel
theorem sourceP386L1236S1O0 : source (386,1236,1,0) = some P386L1236S1O0.box := by decide +kernel
theorem sourceP386L1239S0O0 : source (386,1239,0,0) = some P386L1239S0O0.box := by decide +kernel
theorem sourceP386L1239S1O0 : source (386,1239,1,0) = some P386L1239S1O0.box := by decide +kernel
theorem sourceP386L1317S4O0 : source (386,1317,4,0) = some P386L1317S4O0.box := by decide +kernel
theorem sourceP386L1317S5O0 : source (386,1317,5,0) = some P386L1317S5O0.box := by decide +kernel
theorem sourceP386L1317S6O0 : source (386,1317,6,0) = some P386L1317S6O0.box := by decide +kernel
theorem sourceP386L1317S7O0 : source (386,1317,7,0) = some P386L1317S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (386,1231,11,0) ∨ k = (386,1231,12,0) ∨ k = (386,1231,13,0) ∨ k = (386,1231,14,0) ∨ k = (386,1231,15,0) ∨ k = (386,1231,16,0) ∨ k = (386,1231,17,0) ∨ k = (386,1231,18,0) ∨ k = (386,1236,0,0) ∨ k = (386,1236,1,0) ∨ k = (386,1239,0,0) ∨ k = (386,1239,1,0) ∨ k = (386,1317,4,0) ∨ k = (386,1317,5,0) ∨ k = (386,1317,6,0) ∨ k = (386,1317,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0386.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P386L1231S11O0.box = b := Option.some.inj (sourceP386L1231S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0003.rowP386L1231S11O0 p w inside
  · subst k
    have same : P386L1231S12O0.box = b := Option.some.inj (sourceP386L1231S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0003.rowP386L1231S12O0 p w inside
  · subst k
    have same : P386L1231S13O0.box = b := Option.some.inj (sourceP386L1231S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0003.rowP386L1231S13O0 p w inside
  · subst k
    have same : P386L1231S14O0.box = b := Option.some.inj (sourceP386L1231S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0003.rowP386L1231S14O0 p w inside
  · subst k
    have same : P386L1231S15O0.box = b := Option.some.inj (sourceP386L1231S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0003.rowP386L1231S15O0 p w inside
  · subst k
    have same : P386L1231S16O0.box = b := Option.some.inj (sourceP386L1231S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0003.rowP386L1231S16O0 p w inside
  · subst k
    have same : P386L1231S17O0.box = b := Option.some.inj (sourceP386L1231S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0003.rowP386L1231S17O0 p w inside
  · subst k
    have same : P386L1231S18O0.box = b := Option.some.inj (sourceP386L1231S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0003.rowP386L1231S18O0 p w inside
  · subst k
    have same : P386L1236S0O0.box = b := Option.some.inj (sourceP386L1236S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0003.rowP386L1236S0O0 p w inside
  · subst k
    have same : P386L1236S1O0.box = b := Option.some.inj (sourceP386L1236S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0003.rowP386L1236S1O0 p w inside
  · subst k
    have same : P386L1239S0O0.box = b := Option.some.inj (sourceP386L1239S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0003.rowP386L1239S0O0 p w inside
  · subst k
    have same : P386L1239S1O0.box = b := Option.some.inj (sourceP386L1239S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0003.rowP386L1239S1O0 p w inside
  · subst k
    have same : P386L1317S4O0.box = b := Option.some.inj (sourceP386L1317S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0003.rowP386L1317S4O0 p w inside
  · subst k
    have same : P386L1317S5O0.box = b := Option.some.inj (sourceP386L1317S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0003.rowP386L1317S5O0 p w inside
  · subst k
    have same : P386L1317S6O0.box = b := Option.some.inj (sourceP386L1317S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0003.rowP386L1317S6O0 p w inside
  · subst k
    have same : P386L1317S7O0.box = b := Option.some.inj (sourceP386L1317S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0003.rowP386L1317S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0386Block0003
