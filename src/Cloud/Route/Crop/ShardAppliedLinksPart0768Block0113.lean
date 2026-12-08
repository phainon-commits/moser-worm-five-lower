import Cloud.Route.Crop.AppliedLinksPart0768Block0113
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0113
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27533,4,0),P768L27533S4O0.box),((768,27533,6,0),P768L27533S6O0.box),((768,27533,7,0),P768L27533S7O0.box),((768,27533,8,0),P768L27533S8O0.box),((768,27533,10,0),P768L27533S10O0.box),((768,27533,12,0),P768L27533S12O0.box),((768,27533,17,0),P768L27533S17O0.box),((768,27533,18,0),P768L27533S18O0.box),((768,27533,21,0),P768L27533S21O0.box),((768,27533,24,0),P768L27533S24O0.box),((768,27533,25,0),P768L27533S25O0.box),((768,27533,28,0),P768L27533S28O0.box),((768,27533,29,0),P768L27533S29O0.box),((768,27533,30,0),P768L27533S30O0.box),((768,27533,31,0),P768L27533S31O0.box),((768,27533,32,0),P768L27533S32O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27533S4O0 : source (768,27533,4,0) = some P768L27533S4O0.box := by decide +kernel
theorem sourceP768L27533S6O0 : source (768,27533,6,0) = some P768L27533S6O0.box := by decide +kernel
theorem sourceP768L27533S7O0 : source (768,27533,7,0) = some P768L27533S7O0.box := by decide +kernel
theorem sourceP768L27533S8O0 : source (768,27533,8,0) = some P768L27533S8O0.box := by decide +kernel
theorem sourceP768L27533S10O0 : source (768,27533,10,0) = some P768L27533S10O0.box := by decide +kernel
theorem sourceP768L27533S12O0 : source (768,27533,12,0) = some P768L27533S12O0.box := by decide +kernel
theorem sourceP768L27533S17O0 : source (768,27533,17,0) = some P768L27533S17O0.box := by decide +kernel
theorem sourceP768L27533S18O0 : source (768,27533,18,0) = some P768L27533S18O0.box := by decide +kernel
theorem sourceP768L27533S21O0 : source (768,27533,21,0) = some P768L27533S21O0.box := by decide +kernel
theorem sourceP768L27533S24O0 : source (768,27533,24,0) = some P768L27533S24O0.box := by decide +kernel
theorem sourceP768L27533S25O0 : source (768,27533,25,0) = some P768L27533S25O0.box := by decide +kernel
theorem sourceP768L27533S28O0 : source (768,27533,28,0) = some P768L27533S28O0.box := by decide +kernel
theorem sourceP768L27533S29O0 : source (768,27533,29,0) = some P768L27533S29O0.box := by decide +kernel
theorem sourceP768L27533S30O0 : source (768,27533,30,0) = some P768L27533S30O0.box := by decide +kernel
theorem sourceP768L27533S31O0 : source (768,27533,31,0) = some P768L27533S31O0.box := by decide +kernel
theorem sourceP768L27533S32O0 : source (768,27533,32,0) = some P768L27533S32O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27533,4,0) ∨ k = (768,27533,6,0) ∨ k = (768,27533,7,0) ∨ k = (768,27533,8,0) ∨ k = (768,27533,10,0) ∨ k = (768,27533,12,0) ∨ k = (768,27533,17,0) ∨ k = (768,27533,18,0) ∨ k = (768,27533,21,0) ∨ k = (768,27533,24,0) ∨ k = (768,27533,25,0) ∨ k = (768,27533,28,0) ∨ k = (768,27533,29,0) ∨ k = (768,27533,30,0) ∨ k = (768,27533,31,0) ∨ k = (768,27533,32,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27533S4O0.box = b := Option.some.inj (sourceP768L27533S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0113.rowP768L27533S4O0 p w inside
  · subst k
    have same : P768L27533S6O0.box = b := Option.some.inj (sourceP768L27533S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0113.rowP768L27533S6O0 p w inside
  · subst k
    have same : P768L27533S7O0.box = b := Option.some.inj (sourceP768L27533S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0113.rowP768L27533S7O0 p w inside
  · subst k
    have same : P768L27533S8O0.box = b := Option.some.inj (sourceP768L27533S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0113.rowP768L27533S8O0 p w inside
  · subst k
    have same : P768L27533S10O0.box = b := Option.some.inj (sourceP768L27533S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0113.rowP768L27533S10O0 p w inside
  · subst k
    have same : P768L27533S12O0.box = b := Option.some.inj (sourceP768L27533S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0113.rowP768L27533S12O0 p w inside
  · subst k
    have same : P768L27533S17O0.box = b := Option.some.inj (sourceP768L27533S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0113.rowP768L27533S17O0 p w inside
  · subst k
    have same : P768L27533S18O0.box = b := Option.some.inj (sourceP768L27533S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0113.rowP768L27533S18O0 p w inside
  · subst k
    have same : P768L27533S21O0.box = b := Option.some.inj (sourceP768L27533S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0113.rowP768L27533S21O0 p w inside
  · subst k
    have same : P768L27533S24O0.box = b := Option.some.inj (sourceP768L27533S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0113.rowP768L27533S24O0 p w inside
  · subst k
    have same : P768L27533S25O0.box = b := Option.some.inj (sourceP768L27533S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0113.rowP768L27533S25O0 p w inside
  · subst k
    have same : P768L27533S28O0.box = b := Option.some.inj (sourceP768L27533S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0113.rowP768L27533S28O0 p w inside
  · subst k
    have same : P768L27533S29O0.box = b := Option.some.inj (sourceP768L27533S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0113.rowP768L27533S29O0 p w inside
  · subst k
    have same : P768L27533S30O0.box = b := Option.some.inj (sourceP768L27533S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0113.rowP768L27533S30O0 p w inside
  · subst k
    have same : P768L27533S31O0.box = b := Option.some.inj (sourceP768L27533S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0113.rowP768L27533S31O0 p w inside
  · subst k
    have same : P768L27533S32O0.box = b := Option.some.inj (sourceP768L27533S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0113.rowP768L27533S32O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0113
