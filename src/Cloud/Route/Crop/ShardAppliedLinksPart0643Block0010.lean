import Cloud.Route.Crop.AppliedLinksPart0643Block0010
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((643,4118,11,0),P643L4118S11O0.box),((643,4118,13,0),P643L4118S13O0.box),((643,4118,17,0),P643L4118S17O0.box),((643,4118,21,0),P643L4118S21O0.box),((643,4118,23,0),P643L4118S23O0.box),((643,4118,25,0),P643L4118S25O0.box),((643,4118,26,0),P643L4118S26O0.box),((643,4118,28,0),P643L4118S28O0.box),((643,4118,29,0),P643L4118S29O0.box),((643,4118,31,0),P643L4118S31O0.box),((643,4118,32,0),P643L4118S32O0.box),((643,4118,33,0),P643L4118S33O0.box),((643,4118,37,0),P643L4118S37O0.box),((643,4118,38,0),P643L4118S38O0.box),((643,4123,0,0),P643L4123S0O0.box),((643,4124,0,0),P643L4124S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP643L4118S11O0 : source (643,4118,11,0) = some P643L4118S11O0.box := by decide +kernel
theorem sourceP643L4118S13O0 : source (643,4118,13,0) = some P643L4118S13O0.box := by decide +kernel
theorem sourceP643L4118S17O0 : source (643,4118,17,0) = some P643L4118S17O0.box := by decide +kernel
theorem sourceP643L4118S21O0 : source (643,4118,21,0) = some P643L4118S21O0.box := by decide +kernel
theorem sourceP643L4118S23O0 : source (643,4118,23,0) = some P643L4118S23O0.box := by decide +kernel
theorem sourceP643L4118S25O0 : source (643,4118,25,0) = some P643L4118S25O0.box := by decide +kernel
theorem sourceP643L4118S26O0 : source (643,4118,26,0) = some P643L4118S26O0.box := by decide +kernel
theorem sourceP643L4118S28O0 : source (643,4118,28,0) = some P643L4118S28O0.box := by decide +kernel
theorem sourceP643L4118S29O0 : source (643,4118,29,0) = some P643L4118S29O0.box := by decide +kernel
theorem sourceP643L4118S31O0 : source (643,4118,31,0) = some P643L4118S31O0.box := by decide +kernel
theorem sourceP643L4118S32O0 : source (643,4118,32,0) = some P643L4118S32O0.box := by decide +kernel
theorem sourceP643L4118S33O0 : source (643,4118,33,0) = some P643L4118S33O0.box := by decide +kernel
theorem sourceP643L4118S37O0 : source (643,4118,37,0) = some P643L4118S37O0.box := by decide +kernel
theorem sourceP643L4118S38O0 : source (643,4118,38,0) = some P643L4118S38O0.box := by decide +kernel
theorem sourceP643L4123S0O0 : source (643,4123,0,0) = some P643L4123S0O0.box := by decide +kernel
theorem sourceP643L4124S0O0 : source (643,4124,0,0) = some P643L4124S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (643,4118,11,0) ∨ k = (643,4118,13,0) ∨ k = (643,4118,17,0) ∨ k = (643,4118,21,0) ∨ k = (643,4118,23,0) ∨ k = (643,4118,25,0) ∨ k = (643,4118,26,0) ∨ k = (643,4118,28,0) ∨ k = (643,4118,29,0) ∨ k = (643,4118,31,0) ∨ k = (643,4118,32,0) ∨ k = (643,4118,33,0) ∨ k = (643,4118,37,0) ∨ k = (643,4118,38,0) ∨ k = (643,4123,0,0) ∨ k = (643,4124,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0643.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P643L4118S11O0.box = b := Option.some.inj (sourceP643L4118S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0010.rowP643L4118S11O0 p w inside
  · subst k
    have same : P643L4118S13O0.box = b := Option.some.inj (sourceP643L4118S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0010.rowP643L4118S13O0 p w inside
  · subst k
    have same : P643L4118S17O0.box = b := Option.some.inj (sourceP643L4118S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0010.rowP643L4118S17O0 p w inside
  · subst k
    have same : P643L4118S21O0.box = b := Option.some.inj (sourceP643L4118S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0010.rowP643L4118S21O0 p w inside
  · subst k
    have same : P643L4118S23O0.box = b := Option.some.inj (sourceP643L4118S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0010.rowP643L4118S23O0 p w inside
  · subst k
    have same : P643L4118S25O0.box = b := Option.some.inj (sourceP643L4118S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0010.rowP643L4118S25O0 p w inside
  · subst k
    have same : P643L4118S26O0.box = b := Option.some.inj (sourceP643L4118S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0010.rowP643L4118S26O0 p w inside
  · subst k
    have same : P643L4118S28O0.box = b := Option.some.inj (sourceP643L4118S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0010.rowP643L4118S28O0 p w inside
  · subst k
    have same : P643L4118S29O0.box = b := Option.some.inj (sourceP643L4118S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0010.rowP643L4118S29O0 p w inside
  · subst k
    have same : P643L4118S31O0.box = b := Option.some.inj (sourceP643L4118S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0010.rowP643L4118S31O0 p w inside
  · subst k
    have same : P643L4118S32O0.box = b := Option.some.inj (sourceP643L4118S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0010.rowP643L4118S32O0 p w inside
  · subst k
    have same : P643L4118S33O0.box = b := Option.some.inj (sourceP643L4118S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0010.rowP643L4118S33O0 p w inside
  · subst k
    have same : P643L4118S37O0.box = b := Option.some.inj (sourceP643L4118S37O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0010.rowP643L4118S37O0 p w inside
  · subst k
    have same : P643L4118S38O0.box = b := Option.some.inj (sourceP643L4118S38O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0010.rowP643L4118S38O0 p w inside
  · subst k
    have same : P643L4123S0O0.box = b := Option.some.inj (sourceP643L4123S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0010.rowP643L4123S0O0 p w inside
  · subst k
    have same : P643L4124S0O0.box = b := Option.some.inj (sourceP643L4124S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0010.rowP643L4124S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0010
