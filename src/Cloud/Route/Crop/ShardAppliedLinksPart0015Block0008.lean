import Cloud.Route.Crop.AppliedLinksPart0015Block0008
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0015Block0008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((15,4162,8,0),P15L4162S8O0.box),((15,4162,11,0),P15L4162S11O0.box),((15,4162,12,0),P15L4162S12O0.box),((15,4162,13,0),P15L4162S13O0.box),((15,4162,14,0),P15L4162S14O0.box),((15,4162,18,0),P15L4162S18O0.box),((15,4162,20,0),P15L4162S20O0.box),((15,4162,21,0),P15L4162S21O0.box),((15,4162,22,0),P15L4162S22O0.box),((15,4162,23,0),P15L4162S23O0.box),((15,4162,24,0),P15L4162S24O0.box),((15,4162,25,0),P15L4162S25O0.box),((15,4162,26,0),P15L4162S26O0.box),((15,4162,27,0),P15L4162S27O0.box),((15,4162,28,0),P15L4162S28O0.box),((15,4162,29,0),P15L4162S29O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP15L4162S8O0 : source (15,4162,8,0) = some P15L4162S8O0.box := by decide +kernel
theorem sourceP15L4162S11O0 : source (15,4162,11,0) = some P15L4162S11O0.box := by decide +kernel
theorem sourceP15L4162S12O0 : source (15,4162,12,0) = some P15L4162S12O0.box := by decide +kernel
theorem sourceP15L4162S13O0 : source (15,4162,13,0) = some P15L4162S13O0.box := by decide +kernel
theorem sourceP15L4162S14O0 : source (15,4162,14,0) = some P15L4162S14O0.box := by decide +kernel
theorem sourceP15L4162S18O0 : source (15,4162,18,0) = some P15L4162S18O0.box := by decide +kernel
theorem sourceP15L4162S20O0 : source (15,4162,20,0) = some P15L4162S20O0.box := by decide +kernel
theorem sourceP15L4162S21O0 : source (15,4162,21,0) = some P15L4162S21O0.box := by decide +kernel
theorem sourceP15L4162S22O0 : source (15,4162,22,0) = some P15L4162S22O0.box := by decide +kernel
theorem sourceP15L4162S23O0 : source (15,4162,23,0) = some P15L4162S23O0.box := by decide +kernel
theorem sourceP15L4162S24O0 : source (15,4162,24,0) = some P15L4162S24O0.box := by decide +kernel
theorem sourceP15L4162S25O0 : source (15,4162,25,0) = some P15L4162S25O0.box := by decide +kernel
theorem sourceP15L4162S26O0 : source (15,4162,26,0) = some P15L4162S26O0.box := by decide +kernel
theorem sourceP15L4162S27O0 : source (15,4162,27,0) = some P15L4162S27O0.box := by decide +kernel
theorem sourceP15L4162S28O0 : source (15,4162,28,0) = some P15L4162S28O0.box := by decide +kernel
theorem sourceP15L4162S29O0 : source (15,4162,29,0) = some P15L4162S29O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (15,4162,8,0) ∨ k = (15,4162,11,0) ∨ k = (15,4162,12,0) ∨ k = (15,4162,13,0) ∨ k = (15,4162,14,0) ∨ k = (15,4162,18,0) ∨ k = (15,4162,20,0) ∨ k = (15,4162,21,0) ∨ k = (15,4162,22,0) ∨ k = (15,4162,23,0) ∨ k = (15,4162,24,0) ∨ k = (15,4162,25,0) ∨ k = (15,4162,26,0) ∨ k = (15,4162,27,0) ∨ k = (15,4162,28,0) ∨ k = (15,4162,29,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0015.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P15L4162S8O0.box = b := Option.some.inj (sourceP15L4162S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0008.rowP15L4162S8O0 p w inside
  · subst k
    have same : P15L4162S11O0.box = b := Option.some.inj (sourceP15L4162S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0008.rowP15L4162S11O0 p w inside
  · subst k
    have same : P15L4162S12O0.box = b := Option.some.inj (sourceP15L4162S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0008.rowP15L4162S12O0 p w inside
  · subst k
    have same : P15L4162S13O0.box = b := Option.some.inj (sourceP15L4162S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0008.rowP15L4162S13O0 p w inside
  · subst k
    have same : P15L4162S14O0.box = b := Option.some.inj (sourceP15L4162S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0008.rowP15L4162S14O0 p w inside
  · subst k
    have same : P15L4162S18O0.box = b := Option.some.inj (sourceP15L4162S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0008.rowP15L4162S18O0 p w inside
  · subst k
    have same : P15L4162S20O0.box = b := Option.some.inj (sourceP15L4162S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0008.rowP15L4162S20O0 p w inside
  · subst k
    have same : P15L4162S21O0.box = b := Option.some.inj (sourceP15L4162S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0008.rowP15L4162S21O0 p w inside
  · subst k
    have same : P15L4162S22O0.box = b := Option.some.inj (sourceP15L4162S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0008.rowP15L4162S22O0 p w inside
  · subst k
    have same : P15L4162S23O0.box = b := Option.some.inj (sourceP15L4162S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0008.rowP15L4162S23O0 p w inside
  · subst k
    have same : P15L4162S24O0.box = b := Option.some.inj (sourceP15L4162S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0008.rowP15L4162S24O0 p w inside
  · subst k
    have same : P15L4162S25O0.box = b := Option.some.inj (sourceP15L4162S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0008.rowP15L4162S25O0 p w inside
  · subst k
    have same : P15L4162S26O0.box = b := Option.some.inj (sourceP15L4162S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0008.rowP15L4162S26O0 p w inside
  · subst k
    have same : P15L4162S27O0.box = b := Option.some.inj (sourceP15L4162S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0008.rowP15L4162S27O0 p w inside
  · subst k
    have same : P15L4162S28O0.box = b := Option.some.inj (sourceP15L4162S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0008.rowP15L4162S28O0 p w inside
  · subst k
    have same : P15L4162S29O0.box = b := Option.some.inj (sourceP15L4162S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0008.rowP15L4162S29O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0015Block0008
