import Cloud.Route.Crop.AppliedLinksPart0768Block0291
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0291
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,35916,4,0),P768L35916S4O0.box),((768,35916,5,0),P768L35916S5O0.box),((768,35938,2,0),P768L35938S2O0.box),((768,35947,4,0),P768L35947S4O0.box),((768,35947,10,0),P768L35947S10O0.box),((768,35947,12,0),P768L35947S12O0.box),((768,36002,7,0),P768L36002S7O0.box),((768,36003,26,0),P768L36003S26O0.box),((768,36003,28,0),P768L36003S28O0.box),((768,36003,29,0),P768L36003S29O0.box),((768,36006,27,0),P768L36006S27O0.box),((768,36009,17,0),P768L36009S17O0.box),((768,36009,30,0),P768L36009S30O0.box),((768,36009,31,0),P768L36009S31O0.box),((768,36028,10,0),P768L36028S10O0.box),((768,36031,13,0),P768L36031S13O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L35916S4O0 : source (768,35916,4,0) = some P768L35916S4O0.box := by decide +kernel
theorem sourceP768L35916S5O0 : source (768,35916,5,0) = some P768L35916S5O0.box := by decide +kernel
theorem sourceP768L35938S2O0 : source (768,35938,2,0) = some P768L35938S2O0.box := by decide +kernel
theorem sourceP768L35947S4O0 : source (768,35947,4,0) = some P768L35947S4O0.box := by decide +kernel
theorem sourceP768L35947S10O0 : source (768,35947,10,0) = some P768L35947S10O0.box := by decide +kernel
theorem sourceP768L35947S12O0 : source (768,35947,12,0) = some P768L35947S12O0.box := by decide +kernel
theorem sourceP768L36002S7O0 : source (768,36002,7,0) = some P768L36002S7O0.box := by decide +kernel
theorem sourceP768L36003S26O0 : source (768,36003,26,0) = some P768L36003S26O0.box := by decide +kernel
theorem sourceP768L36003S28O0 : source (768,36003,28,0) = some P768L36003S28O0.box := by decide +kernel
theorem sourceP768L36003S29O0 : source (768,36003,29,0) = some P768L36003S29O0.box := by decide +kernel
theorem sourceP768L36006S27O0 : source (768,36006,27,0) = some P768L36006S27O0.box := by decide +kernel
theorem sourceP768L36009S17O0 : source (768,36009,17,0) = some P768L36009S17O0.box := by decide +kernel
theorem sourceP768L36009S30O0 : source (768,36009,30,0) = some P768L36009S30O0.box := by decide +kernel
theorem sourceP768L36009S31O0 : source (768,36009,31,0) = some P768L36009S31O0.box := by decide +kernel
theorem sourceP768L36028S10O0 : source (768,36028,10,0) = some P768L36028S10O0.box := by decide +kernel
theorem sourceP768L36031S13O0 : source (768,36031,13,0) = some P768L36031S13O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,35916,4,0) ∨ k = (768,35916,5,0) ∨ k = (768,35938,2,0) ∨ k = (768,35947,4,0) ∨ k = (768,35947,10,0) ∨ k = (768,35947,12,0) ∨ k = (768,36002,7,0) ∨ k = (768,36003,26,0) ∨ k = (768,36003,28,0) ∨ k = (768,36003,29,0) ∨ k = (768,36006,27,0) ∨ k = (768,36009,17,0) ∨ k = (768,36009,30,0) ∨ k = (768,36009,31,0) ∨ k = (768,36028,10,0) ∨ k = (768,36031,13,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L35916S4O0.box = b := Option.some.inj (sourceP768L35916S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0291.rowP768L35916S4O0 p w inside
  · subst k
    have same : P768L35916S5O0.box = b := Option.some.inj (sourceP768L35916S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0291.rowP768L35916S5O0 p w inside
  · subst k
    have same : P768L35938S2O0.box = b := Option.some.inj (sourceP768L35938S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0291.rowP768L35938S2O0 p w inside
  · subst k
    have same : P768L35947S4O0.box = b := Option.some.inj (sourceP768L35947S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0291.rowP768L35947S4O0 p w inside
  · subst k
    have same : P768L35947S10O0.box = b := Option.some.inj (sourceP768L35947S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0291.rowP768L35947S10O0 p w inside
  · subst k
    have same : P768L35947S12O0.box = b := Option.some.inj (sourceP768L35947S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0291.rowP768L35947S12O0 p w inside
  · subst k
    have same : P768L36002S7O0.box = b := Option.some.inj (sourceP768L36002S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0291.rowP768L36002S7O0 p w inside
  · subst k
    have same : P768L36003S26O0.box = b := Option.some.inj (sourceP768L36003S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0291.rowP768L36003S26O0 p w inside
  · subst k
    have same : P768L36003S28O0.box = b := Option.some.inj (sourceP768L36003S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0291.rowP768L36003S28O0 p w inside
  · subst k
    have same : P768L36003S29O0.box = b := Option.some.inj (sourceP768L36003S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0291.rowP768L36003S29O0 p w inside
  · subst k
    have same : P768L36006S27O0.box = b := Option.some.inj (sourceP768L36006S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0291.rowP768L36006S27O0 p w inside
  · subst k
    have same : P768L36009S17O0.box = b := Option.some.inj (sourceP768L36009S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0291.rowP768L36009S17O0 p w inside
  · subst k
    have same : P768L36009S30O0.box = b := Option.some.inj (sourceP768L36009S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0291.rowP768L36009S30O0 p w inside
  · subst k
    have same : P768L36009S31O0.box = b := Option.some.inj (sourceP768L36009S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0291.rowP768L36009S31O0 p w inside
  · subst k
    have same : P768L36028S10O0.box = b := Option.some.inj (sourceP768L36028S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0291.rowP768L36028S10O0 p w inside
  · subst k
    have same : P768L36031S13O0.box = b := Option.some.inj (sourceP768L36031S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0291.rowP768L36031S13O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0291
