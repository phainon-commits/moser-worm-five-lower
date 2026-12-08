import Cloud.Route.Crop.AppliedLinksPart0000Block0018
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0018
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,8524,11,0),P0L8524S11O0.box),((0,8524,12,0),P0L8524S12O0.box),((0,8524,13,0),P0L8524S13O0.box),((0,8524,14,0),P0L8524S14O0.box),((0,8524,16,0),P0L8524S16O0.box),((0,8524,17,0),P0L8524S17O0.box),((0,8552,0,0),P0L8552S0O0.box),((0,8552,1,0),P0L8552S1O0.box),((0,8569,0,0),P0L8569S0O0.box),((0,8569,1,0),P0L8569S1O0.box),((0,8569,2,0),P0L8569S2O0.box),((0,8569,4,0),P0L8569S4O0.box),((0,8569,5,0),P0L8569S5O0.box),((0,8569,6,0),P0L8569S6O0.box),((0,8569,7,0),P0L8569S7O0.box),((0,8569,12,0),P0L8569S12O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L8524S11O0 : source (0,8524,11,0) = some P0L8524S11O0.box := by decide +kernel
theorem sourceP0L8524S12O0 : source (0,8524,12,0) = some P0L8524S12O0.box := by decide +kernel
theorem sourceP0L8524S13O0 : source (0,8524,13,0) = some P0L8524S13O0.box := by decide +kernel
theorem sourceP0L8524S14O0 : source (0,8524,14,0) = some P0L8524S14O0.box := by decide +kernel
theorem sourceP0L8524S16O0 : source (0,8524,16,0) = some P0L8524S16O0.box := by decide +kernel
theorem sourceP0L8524S17O0 : source (0,8524,17,0) = some P0L8524S17O0.box := by decide +kernel
theorem sourceP0L8552S0O0 : source (0,8552,0,0) = some P0L8552S0O0.box := by decide +kernel
theorem sourceP0L8552S1O0 : source (0,8552,1,0) = some P0L8552S1O0.box := by decide +kernel
theorem sourceP0L8569S0O0 : source (0,8569,0,0) = some P0L8569S0O0.box := by decide +kernel
theorem sourceP0L8569S1O0 : source (0,8569,1,0) = some P0L8569S1O0.box := by decide +kernel
theorem sourceP0L8569S2O0 : source (0,8569,2,0) = some P0L8569S2O0.box := by decide +kernel
theorem sourceP0L8569S4O0 : source (0,8569,4,0) = some P0L8569S4O0.box := by decide +kernel
theorem sourceP0L8569S5O0 : source (0,8569,5,0) = some P0L8569S5O0.box := by decide +kernel
theorem sourceP0L8569S6O0 : source (0,8569,6,0) = some P0L8569S6O0.box := by decide +kernel
theorem sourceP0L8569S7O0 : source (0,8569,7,0) = some P0L8569S7O0.box := by decide +kernel
theorem sourceP0L8569S12O0 : source (0,8569,12,0) = some P0L8569S12O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,8524,11,0) ∨ k = (0,8524,12,0) ∨ k = (0,8524,13,0) ∨ k = (0,8524,14,0) ∨ k = (0,8524,16,0) ∨ k = (0,8524,17,0) ∨ k = (0,8552,0,0) ∨ k = (0,8552,1,0) ∨ k = (0,8569,0,0) ∨ k = (0,8569,1,0) ∨ k = (0,8569,2,0) ∨ k = (0,8569,4,0) ∨ k = (0,8569,5,0) ∨ k = (0,8569,6,0) ∨ k = (0,8569,7,0) ∨ k = (0,8569,12,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L8524S11O0.box = b := Option.some.inj (sourceP0L8524S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0018.rowP0L8524S11O0 p w inside
  · subst k
    have same : P0L8524S12O0.box = b := Option.some.inj (sourceP0L8524S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0018.rowP0L8524S12O0 p w inside
  · subst k
    have same : P0L8524S13O0.box = b := Option.some.inj (sourceP0L8524S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0018.rowP0L8524S13O0 p w inside
  · subst k
    have same : P0L8524S14O0.box = b := Option.some.inj (sourceP0L8524S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0018.rowP0L8524S14O0 p w inside
  · subst k
    have same : P0L8524S16O0.box = b := Option.some.inj (sourceP0L8524S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0018.rowP0L8524S16O0 p w inside
  · subst k
    have same : P0L8524S17O0.box = b := Option.some.inj (sourceP0L8524S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0018.rowP0L8524S17O0 p w inside
  · subst k
    have same : P0L8552S0O0.box = b := Option.some.inj (sourceP0L8552S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0018.rowP0L8552S0O0 p w inside
  · subst k
    have same : P0L8552S1O0.box = b := Option.some.inj (sourceP0L8552S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0018.rowP0L8552S1O0 p w inside
  · subst k
    have same : P0L8569S0O0.box = b := Option.some.inj (sourceP0L8569S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0018.rowP0L8569S0O0 p w inside
  · subst k
    have same : P0L8569S1O0.box = b := Option.some.inj (sourceP0L8569S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0018.rowP0L8569S1O0 p w inside
  · subst k
    have same : P0L8569S2O0.box = b := Option.some.inj (sourceP0L8569S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0018.rowP0L8569S2O0 p w inside
  · subst k
    have same : P0L8569S4O0.box = b := Option.some.inj (sourceP0L8569S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0018.rowP0L8569S4O0 p w inside
  · subst k
    have same : P0L8569S5O0.box = b := Option.some.inj (sourceP0L8569S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0018.rowP0L8569S5O0 p w inside
  · subst k
    have same : P0L8569S6O0.box = b := Option.some.inj (sourceP0L8569S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0018.rowP0L8569S6O0 p w inside
  · subst k
    have same : P0L8569S7O0.box = b := Option.some.inj (sourceP0L8569S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0018.rowP0L8569S7O0 p w inside
  · subst k
    have same : P0L8569S12O0.box = b := Option.some.inj (sourceP0L8569S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0018.rowP0L8569S12O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0018
