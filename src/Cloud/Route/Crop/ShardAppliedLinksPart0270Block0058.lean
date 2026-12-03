import Cloud.Route.Crop.AppliedLinksPart0270Block0058
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0058
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,17854,8,0),P270L17854S8O0.box),((270,17854,9,0),P270L17854S9O0.box),((270,17854,10,0),P270L17854S10O0.box),((270,17854,11,0),P270L17854S11O0.box),((270,17854,12,0),P270L17854S12O0.box),((270,17854,13,0),P270L17854S13O0.box),((270,17854,14,0),P270L17854S14O0.box),((270,17854,15,0),P270L17854S15O0.box),((270,17854,16,0),P270L17854S16O0.box),((270,17854,17,0),P270L17854S17O0.box),((270,17854,18,0),P270L17854S18O0.box),((270,17854,19,0),P270L17854S19O0.box),((270,17854,20,0),P270L17854S20O0.box),((270,17854,21,0),P270L17854S21O0.box),((270,17854,22,0),P270L17854S22O0.box),((270,17854,23,0),P270L17854S23O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L17854S8O0 : source (270,17854,8,0) = some P270L17854S8O0.box := by decide +kernel
theorem sourceP270L17854S9O0 : source (270,17854,9,0) = some P270L17854S9O0.box := by decide +kernel
theorem sourceP270L17854S10O0 : source (270,17854,10,0) = some P270L17854S10O0.box := by decide +kernel
theorem sourceP270L17854S11O0 : source (270,17854,11,0) = some P270L17854S11O0.box := by decide +kernel
theorem sourceP270L17854S12O0 : source (270,17854,12,0) = some P270L17854S12O0.box := by decide +kernel
theorem sourceP270L17854S13O0 : source (270,17854,13,0) = some P270L17854S13O0.box := by decide +kernel
theorem sourceP270L17854S14O0 : source (270,17854,14,0) = some P270L17854S14O0.box := by decide +kernel
theorem sourceP270L17854S15O0 : source (270,17854,15,0) = some P270L17854S15O0.box := by decide +kernel
theorem sourceP270L17854S16O0 : source (270,17854,16,0) = some P270L17854S16O0.box := by decide +kernel
theorem sourceP270L17854S17O0 : source (270,17854,17,0) = some P270L17854S17O0.box := by decide +kernel
theorem sourceP270L17854S18O0 : source (270,17854,18,0) = some P270L17854S18O0.box := by decide +kernel
theorem sourceP270L17854S19O0 : source (270,17854,19,0) = some P270L17854S19O0.box := by decide +kernel
theorem sourceP270L17854S20O0 : source (270,17854,20,0) = some P270L17854S20O0.box := by decide +kernel
theorem sourceP270L17854S21O0 : source (270,17854,21,0) = some P270L17854S21O0.box := by decide +kernel
theorem sourceP270L17854S22O0 : source (270,17854,22,0) = some P270L17854S22O0.box := by decide +kernel
theorem sourceP270L17854S23O0 : source (270,17854,23,0) = some P270L17854S23O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,17854,8,0) ∨ k = (270,17854,9,0) ∨ k = (270,17854,10,0) ∨ k = (270,17854,11,0) ∨ k = (270,17854,12,0) ∨ k = (270,17854,13,0) ∨ k = (270,17854,14,0) ∨ k = (270,17854,15,0) ∨ k = (270,17854,16,0) ∨ k = (270,17854,17,0) ∨ k = (270,17854,18,0) ∨ k = (270,17854,19,0) ∨ k = (270,17854,20,0) ∨ k = (270,17854,21,0) ∨ k = (270,17854,22,0) ∨ k = (270,17854,23,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L17854S8O0.box = b := Option.some.inj (sourceP270L17854S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0058.rowP270L17854S8O0 p w inside
  · subst k
    have same : P270L17854S9O0.box = b := Option.some.inj (sourceP270L17854S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0058.rowP270L17854S9O0 p w inside
  · subst k
    have same : P270L17854S10O0.box = b := Option.some.inj (sourceP270L17854S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0058.rowP270L17854S10O0 p w inside
  · subst k
    have same : P270L17854S11O0.box = b := Option.some.inj (sourceP270L17854S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0058.rowP270L17854S11O0 p w inside
  · subst k
    have same : P270L17854S12O0.box = b := Option.some.inj (sourceP270L17854S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0058.rowP270L17854S12O0 p w inside
  · subst k
    have same : P270L17854S13O0.box = b := Option.some.inj (sourceP270L17854S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0058.rowP270L17854S13O0 p w inside
  · subst k
    have same : P270L17854S14O0.box = b := Option.some.inj (sourceP270L17854S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0058.rowP270L17854S14O0 p w inside
  · subst k
    have same : P270L17854S15O0.box = b := Option.some.inj (sourceP270L17854S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0058.rowP270L17854S15O0 p w inside
  · subst k
    have same : P270L17854S16O0.box = b := Option.some.inj (sourceP270L17854S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0058.rowP270L17854S16O0 p w inside
  · subst k
    have same : P270L17854S17O0.box = b := Option.some.inj (sourceP270L17854S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0058.rowP270L17854S17O0 p w inside
  · subst k
    have same : P270L17854S18O0.box = b := Option.some.inj (sourceP270L17854S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0058.rowP270L17854S18O0 p w inside
  · subst k
    have same : P270L17854S19O0.box = b := Option.some.inj (sourceP270L17854S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0058.rowP270L17854S19O0 p w inside
  · subst k
    have same : P270L17854S20O0.box = b := Option.some.inj (sourceP270L17854S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0058.rowP270L17854S20O0 p w inside
  · subst k
    have same : P270L17854S21O0.box = b := Option.some.inj (sourceP270L17854S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0058.rowP270L17854S21O0 p w inside
  · subst k
    have same : P270L17854S22O0.box = b := Option.some.inj (sourceP270L17854S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0058.rowP270L17854S22O0 p w inside
  · subst k
    have same : P270L17854S23O0.box = b := Option.some.inj (sourceP270L17854S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0058.rowP270L17854S23O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0058
