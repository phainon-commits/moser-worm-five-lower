import Cloud.Route.Crop.AppliedLinksPart0768Block0155
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0155
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27704,18,0),P768L27704S18O0.box),((768,27704,19,0),P768L27704S19O0.box),((768,27704,20,0),P768L27704S20O0.box),((768,27707,0,0),P768L27707S0O0.box),((768,27707,1,0),P768L27707S1O0.box),((768,27707,2,0),P768L27707S2O0.box),((768,27707,5,0),P768L27707S5O0.box),((768,27707,7,0),P768L27707S7O0.box),((768,27707,8,0),P768L27707S8O0.box),((768,27707,9,0),P768L27707S9O0.box),((768,27707,10,0),P768L27707S10O0.box),((768,27707,13,0),P768L27707S13O0.box),((768,27707,14,0),P768L27707S14O0.box),((768,27707,15,0),P768L27707S15O0.box),((768,27707,17,0),P768L27707S17O0.box),((768,27707,18,0),P768L27707S18O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27704S18O0 : source (768,27704,18,0) = some P768L27704S18O0.box := by decide +kernel
theorem sourceP768L27704S19O0 : source (768,27704,19,0) = some P768L27704S19O0.box := by decide +kernel
theorem sourceP768L27704S20O0 : source (768,27704,20,0) = some P768L27704S20O0.box := by decide +kernel
theorem sourceP768L27707S0O0 : source (768,27707,0,0) = some P768L27707S0O0.box := by decide +kernel
theorem sourceP768L27707S1O0 : source (768,27707,1,0) = some P768L27707S1O0.box := by decide +kernel
theorem sourceP768L27707S2O0 : source (768,27707,2,0) = some P768L27707S2O0.box := by decide +kernel
theorem sourceP768L27707S5O0 : source (768,27707,5,0) = some P768L27707S5O0.box := by decide +kernel
theorem sourceP768L27707S7O0 : source (768,27707,7,0) = some P768L27707S7O0.box := by decide +kernel
theorem sourceP768L27707S8O0 : source (768,27707,8,0) = some P768L27707S8O0.box := by decide +kernel
theorem sourceP768L27707S9O0 : source (768,27707,9,0) = some P768L27707S9O0.box := by decide +kernel
theorem sourceP768L27707S10O0 : source (768,27707,10,0) = some P768L27707S10O0.box := by decide +kernel
theorem sourceP768L27707S13O0 : source (768,27707,13,0) = some P768L27707S13O0.box := by decide +kernel
theorem sourceP768L27707S14O0 : source (768,27707,14,0) = some P768L27707S14O0.box := by decide +kernel
theorem sourceP768L27707S15O0 : source (768,27707,15,0) = some P768L27707S15O0.box := by decide +kernel
theorem sourceP768L27707S17O0 : source (768,27707,17,0) = some P768L27707S17O0.box := by decide +kernel
theorem sourceP768L27707S18O0 : source (768,27707,18,0) = some P768L27707S18O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27704,18,0) ∨ k = (768,27704,19,0) ∨ k = (768,27704,20,0) ∨ k = (768,27707,0,0) ∨ k = (768,27707,1,0) ∨ k = (768,27707,2,0) ∨ k = (768,27707,5,0) ∨ k = (768,27707,7,0) ∨ k = (768,27707,8,0) ∨ k = (768,27707,9,0) ∨ k = (768,27707,10,0) ∨ k = (768,27707,13,0) ∨ k = (768,27707,14,0) ∨ k = (768,27707,15,0) ∨ k = (768,27707,17,0) ∨ k = (768,27707,18,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27704S18O0.box = b := Option.some.inj (sourceP768L27704S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0155.rowP768L27704S18O0 p w inside
  · subst k
    have same : P768L27704S19O0.box = b := Option.some.inj (sourceP768L27704S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0155.rowP768L27704S19O0 p w inside
  · subst k
    have same : P768L27704S20O0.box = b := Option.some.inj (sourceP768L27704S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0155.rowP768L27704S20O0 p w inside
  · subst k
    have same : P768L27707S0O0.box = b := Option.some.inj (sourceP768L27707S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0155.rowP768L27707S0O0 p w inside
  · subst k
    have same : P768L27707S1O0.box = b := Option.some.inj (sourceP768L27707S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0155.rowP768L27707S1O0 p w inside
  · subst k
    have same : P768L27707S2O0.box = b := Option.some.inj (sourceP768L27707S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0155.rowP768L27707S2O0 p w inside
  · subst k
    have same : P768L27707S5O0.box = b := Option.some.inj (sourceP768L27707S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0155.rowP768L27707S5O0 p w inside
  · subst k
    have same : P768L27707S7O0.box = b := Option.some.inj (sourceP768L27707S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0155.rowP768L27707S7O0 p w inside
  · subst k
    have same : P768L27707S8O0.box = b := Option.some.inj (sourceP768L27707S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0155.rowP768L27707S8O0 p w inside
  · subst k
    have same : P768L27707S9O0.box = b := Option.some.inj (sourceP768L27707S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0155.rowP768L27707S9O0 p w inside
  · subst k
    have same : P768L27707S10O0.box = b := Option.some.inj (sourceP768L27707S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0155.rowP768L27707S10O0 p w inside
  · subst k
    have same : P768L27707S13O0.box = b := Option.some.inj (sourceP768L27707S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0155.rowP768L27707S13O0 p w inside
  · subst k
    have same : P768L27707S14O0.box = b := Option.some.inj (sourceP768L27707S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0155.rowP768L27707S14O0 p w inside
  · subst k
    have same : P768L27707S15O0.box = b := Option.some.inj (sourceP768L27707S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0155.rowP768L27707S15O0 p w inside
  · subst k
    have same : P768L27707S17O0.box = b := Option.some.inj (sourceP768L27707S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0155.rowP768L27707S17O0 p w inside
  · subst k
    have same : P768L27707S18O0.box = b := Option.some.inj (sourceP768L27707S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0155.rowP768L27707S18O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0155
