import Cloud.Route.Crop.AppliedLinksPart0768Block0182
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0182
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,28875,4,0),P768L28875S4O0.box),((768,28875,5,0),P768L28875S5O0.box),((768,28875,6,0),P768L28875S6O0.box),((768,28875,7,0),P768L28875S7O0.box),((768,28877,2,0),P768L28877S2O0.box),((768,28877,4,0),P768L28877S4O0.box),((768,28877,7,0),P768L28877S7O0.box),((768,28877,8,0),P768L28877S8O0.box),((768,28877,9,0),P768L28877S9O0.box),((768,28877,10,0),P768L28877S10O0.box),((768,28878,5,0),P768L28878S5O0.box),((768,28878,6,0),P768L28878S6O0.box),((768,28878,7,0),P768L28878S7O0.box),((768,28878,8,0),P768L28878S8O0.box),((768,28880,2,0),P768L28880S2O0.box),((768,28880,4,0),P768L28880S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L28875S4O0 : source (768,28875,4,0) = some P768L28875S4O0.box := by decide +kernel
theorem sourceP768L28875S5O0 : source (768,28875,5,0) = some P768L28875S5O0.box := by decide +kernel
theorem sourceP768L28875S6O0 : source (768,28875,6,0) = some P768L28875S6O0.box := by decide +kernel
theorem sourceP768L28875S7O0 : source (768,28875,7,0) = some P768L28875S7O0.box := by decide +kernel
theorem sourceP768L28877S2O0 : source (768,28877,2,0) = some P768L28877S2O0.box := by decide +kernel
theorem sourceP768L28877S4O0 : source (768,28877,4,0) = some P768L28877S4O0.box := by decide +kernel
theorem sourceP768L28877S7O0 : source (768,28877,7,0) = some P768L28877S7O0.box := by decide +kernel
theorem sourceP768L28877S8O0 : source (768,28877,8,0) = some P768L28877S8O0.box := by decide +kernel
theorem sourceP768L28877S9O0 : source (768,28877,9,0) = some P768L28877S9O0.box := by decide +kernel
theorem sourceP768L28877S10O0 : source (768,28877,10,0) = some P768L28877S10O0.box := by decide +kernel
theorem sourceP768L28878S5O0 : source (768,28878,5,0) = some P768L28878S5O0.box := by decide +kernel
theorem sourceP768L28878S6O0 : source (768,28878,6,0) = some P768L28878S6O0.box := by decide +kernel
theorem sourceP768L28878S7O0 : source (768,28878,7,0) = some P768L28878S7O0.box := by decide +kernel
theorem sourceP768L28878S8O0 : source (768,28878,8,0) = some P768L28878S8O0.box := by decide +kernel
theorem sourceP768L28880S2O0 : source (768,28880,2,0) = some P768L28880S2O0.box := by decide +kernel
theorem sourceP768L28880S4O0 : source (768,28880,4,0) = some P768L28880S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,28875,4,0) ∨ k = (768,28875,5,0) ∨ k = (768,28875,6,0) ∨ k = (768,28875,7,0) ∨ k = (768,28877,2,0) ∨ k = (768,28877,4,0) ∨ k = (768,28877,7,0) ∨ k = (768,28877,8,0) ∨ k = (768,28877,9,0) ∨ k = (768,28877,10,0) ∨ k = (768,28878,5,0) ∨ k = (768,28878,6,0) ∨ k = (768,28878,7,0) ∨ k = (768,28878,8,0) ∨ k = (768,28880,2,0) ∨ k = (768,28880,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L28875S4O0.box = b := Option.some.inj (sourceP768L28875S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0182.rowP768L28875S4O0 p w inside
  · subst k
    have same : P768L28875S5O0.box = b := Option.some.inj (sourceP768L28875S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0182.rowP768L28875S5O0 p w inside
  · subst k
    have same : P768L28875S6O0.box = b := Option.some.inj (sourceP768L28875S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0182.rowP768L28875S6O0 p w inside
  · subst k
    have same : P768L28875S7O0.box = b := Option.some.inj (sourceP768L28875S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0182.rowP768L28875S7O0 p w inside
  · subst k
    have same : P768L28877S2O0.box = b := Option.some.inj (sourceP768L28877S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0182.rowP768L28877S2O0 p w inside
  · subst k
    have same : P768L28877S4O0.box = b := Option.some.inj (sourceP768L28877S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0182.rowP768L28877S4O0 p w inside
  · subst k
    have same : P768L28877S7O0.box = b := Option.some.inj (sourceP768L28877S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0182.rowP768L28877S7O0 p w inside
  · subst k
    have same : P768L28877S8O0.box = b := Option.some.inj (sourceP768L28877S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0182.rowP768L28877S8O0 p w inside
  · subst k
    have same : P768L28877S9O0.box = b := Option.some.inj (sourceP768L28877S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0182.rowP768L28877S9O0 p w inside
  · subst k
    have same : P768L28877S10O0.box = b := Option.some.inj (sourceP768L28877S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0182.rowP768L28877S10O0 p w inside
  · subst k
    have same : P768L28878S5O0.box = b := Option.some.inj (sourceP768L28878S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0182.rowP768L28878S5O0 p w inside
  · subst k
    have same : P768L28878S6O0.box = b := Option.some.inj (sourceP768L28878S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0182.rowP768L28878S6O0 p w inside
  · subst k
    have same : P768L28878S7O0.box = b := Option.some.inj (sourceP768L28878S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0182.rowP768L28878S7O0 p w inside
  · subst k
    have same : P768L28878S8O0.box = b := Option.some.inj (sourceP768L28878S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0182.rowP768L28878S8O0 p w inside
  · subst k
    have same : P768L28880S2O0.box = b := Option.some.inj (sourceP768L28880S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0182.rowP768L28880S2O0 p w inside
  · subst k
    have same : P768L28880S4O0.box = b := Option.some.inj (sourceP768L28880S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0182.rowP768L28880S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0182
