import Cloud.Route.Crop.AppliedLinksPart0382Block0022
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0022
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,10685,5,0),P382L10685S5O0.box),((382,10685,7,0),P382L10685S7O0.box),((382,10685,9,0),P382L10685S9O0.box),((382,10685,11,0),P382L10685S11O0.box),((382,10685,12,0),P382L10685S12O0.box),((382,10696,4,0),P382L10696S4O0.box),((382,10696,5,0),P382L10696S5O0.box),((382,10722,5,0),P382L10722S5O0.box),((382,10722,6,0),P382L10722S6O0.box),((382,10722,7,0),P382L10722S7O0.box),((382,10723,5,0),P382L10723S5O0.box),((382,10723,6,0),P382L10723S6O0.box),((382,10723,7,0),P382L10723S7O0.box),((382,10723,8,0),P382L10723S8O0.box),((382,10750,2,0),P382L10750S2O0.box),((382,10750,4,0),P382L10750S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L10685S5O0 : source (382,10685,5,0) = some P382L10685S5O0.box := by decide +kernel
theorem sourceP382L10685S7O0 : source (382,10685,7,0) = some P382L10685S7O0.box := by decide +kernel
theorem sourceP382L10685S9O0 : source (382,10685,9,0) = some P382L10685S9O0.box := by decide +kernel
theorem sourceP382L10685S11O0 : source (382,10685,11,0) = some P382L10685S11O0.box := by decide +kernel
theorem sourceP382L10685S12O0 : source (382,10685,12,0) = some P382L10685S12O0.box := by decide +kernel
theorem sourceP382L10696S4O0 : source (382,10696,4,0) = some P382L10696S4O0.box := by decide +kernel
theorem sourceP382L10696S5O0 : source (382,10696,5,0) = some P382L10696S5O0.box := by decide +kernel
theorem sourceP382L10722S5O0 : source (382,10722,5,0) = some P382L10722S5O0.box := by decide +kernel
theorem sourceP382L10722S6O0 : source (382,10722,6,0) = some P382L10722S6O0.box := by decide +kernel
theorem sourceP382L10722S7O0 : source (382,10722,7,0) = some P382L10722S7O0.box := by decide +kernel
theorem sourceP382L10723S5O0 : source (382,10723,5,0) = some P382L10723S5O0.box := by decide +kernel
theorem sourceP382L10723S6O0 : source (382,10723,6,0) = some P382L10723S6O0.box := by decide +kernel
theorem sourceP382L10723S7O0 : source (382,10723,7,0) = some P382L10723S7O0.box := by decide +kernel
theorem sourceP382L10723S8O0 : source (382,10723,8,0) = some P382L10723S8O0.box := by decide +kernel
theorem sourceP382L10750S2O0 : source (382,10750,2,0) = some P382L10750S2O0.box := by decide +kernel
theorem sourceP382L10750S4O0 : source (382,10750,4,0) = some P382L10750S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,10685,5,0) ∨ k = (382,10685,7,0) ∨ k = (382,10685,9,0) ∨ k = (382,10685,11,0) ∨ k = (382,10685,12,0) ∨ k = (382,10696,4,0) ∨ k = (382,10696,5,0) ∨ k = (382,10722,5,0) ∨ k = (382,10722,6,0) ∨ k = (382,10722,7,0) ∨ k = (382,10723,5,0) ∨ k = (382,10723,6,0) ∨ k = (382,10723,7,0) ∨ k = (382,10723,8,0) ∨ k = (382,10750,2,0) ∨ k = (382,10750,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L10685S5O0.box = b := Option.some.inj (sourceP382L10685S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0022.rowP382L10685S5O0 p w inside
  · subst k
    have same : P382L10685S7O0.box = b := Option.some.inj (sourceP382L10685S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0022.rowP382L10685S7O0 p w inside
  · subst k
    have same : P382L10685S9O0.box = b := Option.some.inj (sourceP382L10685S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0022.rowP382L10685S9O0 p w inside
  · subst k
    have same : P382L10685S11O0.box = b := Option.some.inj (sourceP382L10685S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0022.rowP382L10685S11O0 p w inside
  · subst k
    have same : P382L10685S12O0.box = b := Option.some.inj (sourceP382L10685S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0022.rowP382L10685S12O0 p w inside
  · subst k
    have same : P382L10696S4O0.box = b := Option.some.inj (sourceP382L10696S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0022.rowP382L10696S4O0 p w inside
  · subst k
    have same : P382L10696S5O0.box = b := Option.some.inj (sourceP382L10696S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0022.rowP382L10696S5O0 p w inside
  · subst k
    have same : P382L10722S5O0.box = b := Option.some.inj (sourceP382L10722S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0022.rowP382L10722S5O0 p w inside
  · subst k
    have same : P382L10722S6O0.box = b := Option.some.inj (sourceP382L10722S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0022.rowP382L10722S6O0 p w inside
  · subst k
    have same : P382L10722S7O0.box = b := Option.some.inj (sourceP382L10722S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0022.rowP382L10722S7O0 p w inside
  · subst k
    have same : P382L10723S5O0.box = b := Option.some.inj (sourceP382L10723S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0022.rowP382L10723S5O0 p w inside
  · subst k
    have same : P382L10723S6O0.box = b := Option.some.inj (sourceP382L10723S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0022.rowP382L10723S6O0 p w inside
  · subst k
    have same : P382L10723S7O0.box = b := Option.some.inj (sourceP382L10723S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0022.rowP382L10723S7O0 p w inside
  · subst k
    have same : P382L10723S8O0.box = b := Option.some.inj (sourceP382L10723S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0022.rowP382L10723S8O0 p w inside
  · subst k
    have same : P382L10750S2O0.box = b := Option.some.inj (sourceP382L10750S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0022.rowP382L10750S2O0 p w inside
  · subst k
    have same : P382L10750S4O0.box = b := Option.some.inj (sourceP382L10750S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0022.rowP382L10750S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0022
