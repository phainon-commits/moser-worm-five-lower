import Cloud.Route.Crop.AppliedLinksPart0527Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,328,7,0),P527L328S7O0.box),((527,328,8,0),P527L328S8O0.box),((527,328,9,0),P527L328S9O0.box),((527,328,10,0),P527L328S10O0.box),((527,328,11,0),P527L328S11O0.box),((527,328,12,0),P527L328S12O0.box),((527,328,13,0),P527L328S13O0.box),((527,328,14,0),P527L328S14O0.box),((527,328,15,0),P527L328S15O0.box),((527,328,16,0),P527L328S16O0.box),((527,328,17,0),P527L328S17O0.box),((527,328,18,0),P527L328S18O0.box),((527,328,19,0),P527L328S19O0.box),((527,352,0,0),P527L352S0O0.box),((527,352,1,0),P527L352S1O0.box),((527,352,2,0),P527L352S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L328S7O0 : source (527,328,7,0) = some P527L328S7O0.box := by decide +kernel
theorem sourceP527L328S8O0 : source (527,328,8,0) = some P527L328S8O0.box := by decide +kernel
theorem sourceP527L328S9O0 : source (527,328,9,0) = some P527L328S9O0.box := by decide +kernel
theorem sourceP527L328S10O0 : source (527,328,10,0) = some P527L328S10O0.box := by decide +kernel
theorem sourceP527L328S11O0 : source (527,328,11,0) = some P527L328S11O0.box := by decide +kernel
theorem sourceP527L328S12O0 : source (527,328,12,0) = some P527L328S12O0.box := by decide +kernel
theorem sourceP527L328S13O0 : source (527,328,13,0) = some P527L328S13O0.box := by decide +kernel
theorem sourceP527L328S14O0 : source (527,328,14,0) = some P527L328S14O0.box := by decide +kernel
theorem sourceP527L328S15O0 : source (527,328,15,0) = some P527L328S15O0.box := by decide +kernel
theorem sourceP527L328S16O0 : source (527,328,16,0) = some P527L328S16O0.box := by decide +kernel
theorem sourceP527L328S17O0 : source (527,328,17,0) = some P527L328S17O0.box := by decide +kernel
theorem sourceP527L328S18O0 : source (527,328,18,0) = some P527L328S18O0.box := by decide +kernel
theorem sourceP527L328S19O0 : source (527,328,19,0) = some P527L328S19O0.box := by decide +kernel
theorem sourceP527L352S0O0 : source (527,352,0,0) = some P527L352S0O0.box := by decide +kernel
theorem sourceP527L352S1O0 : source (527,352,1,0) = some P527L352S1O0.box := by decide +kernel
theorem sourceP527L352S2O0 : source (527,352,2,0) = some P527L352S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,328,7,0) ∨ k = (527,328,8,0) ∨ k = (527,328,9,0) ∨ k = (527,328,10,0) ∨ k = (527,328,11,0) ∨ k = (527,328,12,0) ∨ k = (527,328,13,0) ∨ k = (527,328,14,0) ∨ k = (527,328,15,0) ∨ k = (527,328,16,0) ∨ k = (527,328,17,0) ∨ k = (527,328,18,0) ∨ k = (527,328,19,0) ∨ k = (527,352,0,0) ∨ k = (527,352,1,0) ∨ k = (527,352,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L328S7O0.box = b := Option.some.inj (sourceP527L328S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0001.rowP527L328S7O0 p w inside
  · subst k
    have same : P527L328S8O0.box = b := Option.some.inj (sourceP527L328S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0001.rowP527L328S8O0 p w inside
  · subst k
    have same : P527L328S9O0.box = b := Option.some.inj (sourceP527L328S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0001.rowP527L328S9O0 p w inside
  · subst k
    have same : P527L328S10O0.box = b := Option.some.inj (sourceP527L328S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0001.rowP527L328S10O0 p w inside
  · subst k
    have same : P527L328S11O0.box = b := Option.some.inj (sourceP527L328S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0001.rowP527L328S11O0 p w inside
  · subst k
    have same : P527L328S12O0.box = b := Option.some.inj (sourceP527L328S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0001.rowP527L328S12O0 p w inside
  · subst k
    have same : P527L328S13O0.box = b := Option.some.inj (sourceP527L328S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0001.rowP527L328S13O0 p w inside
  · subst k
    have same : P527L328S14O0.box = b := Option.some.inj (sourceP527L328S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0001.rowP527L328S14O0 p w inside
  · subst k
    have same : P527L328S15O0.box = b := Option.some.inj (sourceP527L328S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0001.rowP527L328S15O0 p w inside
  · subst k
    have same : P527L328S16O0.box = b := Option.some.inj (sourceP527L328S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0001.rowP527L328S16O0 p w inside
  · subst k
    have same : P527L328S17O0.box = b := Option.some.inj (sourceP527L328S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0001.rowP527L328S17O0 p w inside
  · subst k
    have same : P527L328S18O0.box = b := Option.some.inj (sourceP527L328S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0001.rowP527L328S18O0 p w inside
  · subst k
    have same : P527L328S19O0.box = b := Option.some.inj (sourceP527L328S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0001.rowP527L328S19O0 p w inside
  · subst k
    have same : P527L352S0O0.box = b := Option.some.inj (sourceP527L352S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0001.rowP527L352S0O0 p w inside
  · subst k
    have same : P527L352S1O0.box = b := Option.some.inj (sourceP527L352S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0001.rowP527L352S1O0 p w inside
  · subst k
    have same : P527L352S2O0.box = b := Option.some.inj (sourceP527L352S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0001.rowP527L352S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0001
