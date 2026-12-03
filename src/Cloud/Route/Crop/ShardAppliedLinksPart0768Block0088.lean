import Cloud.Route.Crop.AppliedLinksPart0768Block0088
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0088
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27201,7,0),P768L27201S7O0.box),((768,27201,8,0),P768L27201S8O0.box),((768,27204,1,0),P768L27204S1O0.box),((768,27204,2,0),P768L27204S2O0.box),((768,27204,4,0),P768L27204S4O0.box),((768,27206,2,0),P768L27206S2O0.box),((768,27206,5,0),P768L27206S5O0.box),((768,27206,6,0),P768L27206S6O0.box),((768,27206,8,0),P768L27206S8O0.box),((768,27211,1,0),P768L27211S1O0.box),((768,27211,2,0),P768L27211S2O0.box),((768,27214,4,0),P768L27214S4O0.box),((768,27214,5,0),P768L27214S5O0.box),((768,27215,5,0),P768L27215S5O0.box),((768,27215,7,0),P768L27215S7O0.box),((768,27223,0,0),P768L27223S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27201S7O0 : source (768,27201,7,0) = some P768L27201S7O0.box := by decide +kernel
theorem sourceP768L27201S8O0 : source (768,27201,8,0) = some P768L27201S8O0.box := by decide +kernel
theorem sourceP768L27204S1O0 : source (768,27204,1,0) = some P768L27204S1O0.box := by decide +kernel
theorem sourceP768L27204S2O0 : source (768,27204,2,0) = some P768L27204S2O0.box := by decide +kernel
theorem sourceP768L27204S4O0 : source (768,27204,4,0) = some P768L27204S4O0.box := by decide +kernel
theorem sourceP768L27206S2O0 : source (768,27206,2,0) = some P768L27206S2O0.box := by decide +kernel
theorem sourceP768L27206S5O0 : source (768,27206,5,0) = some P768L27206S5O0.box := by decide +kernel
theorem sourceP768L27206S6O0 : source (768,27206,6,0) = some P768L27206S6O0.box := by decide +kernel
theorem sourceP768L27206S8O0 : source (768,27206,8,0) = some P768L27206S8O0.box := by decide +kernel
theorem sourceP768L27211S1O0 : source (768,27211,1,0) = some P768L27211S1O0.box := by decide +kernel
theorem sourceP768L27211S2O0 : source (768,27211,2,0) = some P768L27211S2O0.box := by decide +kernel
theorem sourceP768L27214S4O0 : source (768,27214,4,0) = some P768L27214S4O0.box := by decide +kernel
theorem sourceP768L27214S5O0 : source (768,27214,5,0) = some P768L27214S5O0.box := by decide +kernel
theorem sourceP768L27215S5O0 : source (768,27215,5,0) = some P768L27215S5O0.box := by decide +kernel
theorem sourceP768L27215S7O0 : source (768,27215,7,0) = some P768L27215S7O0.box := by decide +kernel
theorem sourceP768L27223S0O0 : source (768,27223,0,0) = some P768L27223S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27201,7,0) ∨ k = (768,27201,8,0) ∨ k = (768,27204,1,0) ∨ k = (768,27204,2,0) ∨ k = (768,27204,4,0) ∨ k = (768,27206,2,0) ∨ k = (768,27206,5,0) ∨ k = (768,27206,6,0) ∨ k = (768,27206,8,0) ∨ k = (768,27211,1,0) ∨ k = (768,27211,2,0) ∨ k = (768,27214,4,0) ∨ k = (768,27214,5,0) ∨ k = (768,27215,5,0) ∨ k = (768,27215,7,0) ∨ k = (768,27223,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27201S7O0.box = b := Option.some.inj (sourceP768L27201S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0088.rowP768L27201S7O0 p w inside
  · subst k
    have same : P768L27201S8O0.box = b := Option.some.inj (sourceP768L27201S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0088.rowP768L27201S8O0 p w inside
  · subst k
    have same : P768L27204S1O0.box = b := Option.some.inj (sourceP768L27204S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0088.rowP768L27204S1O0 p w inside
  · subst k
    have same : P768L27204S2O0.box = b := Option.some.inj (sourceP768L27204S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0088.rowP768L27204S2O0 p w inside
  · subst k
    have same : P768L27204S4O0.box = b := Option.some.inj (sourceP768L27204S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0088.rowP768L27204S4O0 p w inside
  · subst k
    have same : P768L27206S2O0.box = b := Option.some.inj (sourceP768L27206S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0088.rowP768L27206S2O0 p w inside
  · subst k
    have same : P768L27206S5O0.box = b := Option.some.inj (sourceP768L27206S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0088.rowP768L27206S5O0 p w inside
  · subst k
    have same : P768L27206S6O0.box = b := Option.some.inj (sourceP768L27206S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0088.rowP768L27206S6O0 p w inside
  · subst k
    have same : P768L27206S8O0.box = b := Option.some.inj (sourceP768L27206S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0088.rowP768L27206S8O0 p w inside
  · subst k
    have same : P768L27211S1O0.box = b := Option.some.inj (sourceP768L27211S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0088.rowP768L27211S1O0 p w inside
  · subst k
    have same : P768L27211S2O0.box = b := Option.some.inj (sourceP768L27211S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0088.rowP768L27211S2O0 p w inside
  · subst k
    have same : P768L27214S4O0.box = b := Option.some.inj (sourceP768L27214S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0088.rowP768L27214S4O0 p w inside
  · subst k
    have same : P768L27214S5O0.box = b := Option.some.inj (sourceP768L27214S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0088.rowP768L27214S5O0 p w inside
  · subst k
    have same : P768L27215S5O0.box = b := Option.some.inj (sourceP768L27215S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0088.rowP768L27215S5O0 p w inside
  · subst k
    have same : P768L27215S7O0.box = b := Option.some.inj (sourceP768L27215S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0088.rowP768L27215S7O0 p w inside
  · subst k
    have same : P768L27223S0O0.box = b := Option.some.inj (sourceP768L27223S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0088.rowP768L27223S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0088
