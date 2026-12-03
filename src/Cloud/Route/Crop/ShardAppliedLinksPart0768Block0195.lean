import Cloud.Route.Crop.AppliedLinksPart0768Block0195
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0195
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,29307,1,0),P768L29307S1O0.box),((768,29307,6,0),P768L29307S6O0.box),((768,29307,7,0),P768L29307S7O0.box),((768,29307,10,0),P768L29307S10O0.box),((768,29315,9,0),P768L29315S9O0.box),((768,29315,10,0),P768L29315S10O0.box),((768,29315,11,0),P768L29315S11O0.box),((768,29315,15,0),P768L29315S15O0.box),((768,29315,16,0),P768L29315S16O0.box),((768,29319,8,0),P768L29319S8O0.box),((768,29319,9,0),P768L29319S9O0.box),((768,29319,12,0),P768L29319S12O0.box),((768,29319,14,0),P768L29319S14O0.box),((768,29319,15,0),P768L29319S15O0.box),((768,29322,9,0),P768L29322S9O0.box),((768,29322,10,0),P768L29322S10O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L29307S1O0 : source (768,29307,1,0) = some P768L29307S1O0.box := by decide +kernel
theorem sourceP768L29307S6O0 : source (768,29307,6,0) = some P768L29307S6O0.box := by decide +kernel
theorem sourceP768L29307S7O0 : source (768,29307,7,0) = some P768L29307S7O0.box := by decide +kernel
theorem sourceP768L29307S10O0 : source (768,29307,10,0) = some P768L29307S10O0.box := by decide +kernel
theorem sourceP768L29315S9O0 : source (768,29315,9,0) = some P768L29315S9O0.box := by decide +kernel
theorem sourceP768L29315S10O0 : source (768,29315,10,0) = some P768L29315S10O0.box := by decide +kernel
theorem sourceP768L29315S11O0 : source (768,29315,11,0) = some P768L29315S11O0.box := by decide +kernel
theorem sourceP768L29315S15O0 : source (768,29315,15,0) = some P768L29315S15O0.box := by decide +kernel
theorem sourceP768L29315S16O0 : source (768,29315,16,0) = some P768L29315S16O0.box := by decide +kernel
theorem sourceP768L29319S8O0 : source (768,29319,8,0) = some P768L29319S8O0.box := by decide +kernel
theorem sourceP768L29319S9O0 : source (768,29319,9,0) = some P768L29319S9O0.box := by decide +kernel
theorem sourceP768L29319S12O0 : source (768,29319,12,0) = some P768L29319S12O0.box := by decide +kernel
theorem sourceP768L29319S14O0 : source (768,29319,14,0) = some P768L29319S14O0.box := by decide +kernel
theorem sourceP768L29319S15O0 : source (768,29319,15,0) = some P768L29319S15O0.box := by decide +kernel
theorem sourceP768L29322S9O0 : source (768,29322,9,0) = some P768L29322S9O0.box := by decide +kernel
theorem sourceP768L29322S10O0 : source (768,29322,10,0) = some P768L29322S10O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,29307,1,0) ∨ k = (768,29307,6,0) ∨ k = (768,29307,7,0) ∨ k = (768,29307,10,0) ∨ k = (768,29315,9,0) ∨ k = (768,29315,10,0) ∨ k = (768,29315,11,0) ∨ k = (768,29315,15,0) ∨ k = (768,29315,16,0) ∨ k = (768,29319,8,0) ∨ k = (768,29319,9,0) ∨ k = (768,29319,12,0) ∨ k = (768,29319,14,0) ∨ k = (768,29319,15,0) ∨ k = (768,29322,9,0) ∨ k = (768,29322,10,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L29307S1O0.box = b := Option.some.inj (sourceP768L29307S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0195.rowP768L29307S1O0 p w inside
  · subst k
    have same : P768L29307S6O0.box = b := Option.some.inj (sourceP768L29307S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0195.rowP768L29307S6O0 p w inside
  · subst k
    have same : P768L29307S7O0.box = b := Option.some.inj (sourceP768L29307S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0195.rowP768L29307S7O0 p w inside
  · subst k
    have same : P768L29307S10O0.box = b := Option.some.inj (sourceP768L29307S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0195.rowP768L29307S10O0 p w inside
  · subst k
    have same : P768L29315S9O0.box = b := Option.some.inj (sourceP768L29315S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0195.rowP768L29315S9O0 p w inside
  · subst k
    have same : P768L29315S10O0.box = b := Option.some.inj (sourceP768L29315S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0195.rowP768L29315S10O0 p w inside
  · subst k
    have same : P768L29315S11O0.box = b := Option.some.inj (sourceP768L29315S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0195.rowP768L29315S11O0 p w inside
  · subst k
    have same : P768L29315S15O0.box = b := Option.some.inj (sourceP768L29315S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0195.rowP768L29315S15O0 p w inside
  · subst k
    have same : P768L29315S16O0.box = b := Option.some.inj (sourceP768L29315S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0195.rowP768L29315S16O0 p w inside
  · subst k
    have same : P768L29319S8O0.box = b := Option.some.inj (sourceP768L29319S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0195.rowP768L29319S8O0 p w inside
  · subst k
    have same : P768L29319S9O0.box = b := Option.some.inj (sourceP768L29319S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0195.rowP768L29319S9O0 p w inside
  · subst k
    have same : P768L29319S12O0.box = b := Option.some.inj (sourceP768L29319S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0195.rowP768L29319S12O0 p w inside
  · subst k
    have same : P768L29319S14O0.box = b := Option.some.inj (sourceP768L29319S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0195.rowP768L29319S14O0 p w inside
  · subst k
    have same : P768L29319S15O0.box = b := Option.some.inj (sourceP768L29319S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0195.rowP768L29319S15O0 p w inside
  · subst k
    have same : P768L29322S9O0.box = b := Option.some.inj (sourceP768L29322S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0195.rowP768L29322S9O0 p w inside
  · subst k
    have same : P768L29322S10O0.box = b := Option.some.inj (sourceP768L29322S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0195.rowP768L29322S10O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0195
