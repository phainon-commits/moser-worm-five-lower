import Cloud.Route.Crop.AppliedLinksPart0382Block0023
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0023
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,10750,5,0),P382L10750S5O0.box),((382,10784,0,0),P382L10784S0O0.box),((382,10807,0,0),P382L10807S0O0.box),((382,10807,1,0),P382L10807S1O0.box),((382,10807,2,0),P382L10807S2O0.box),((382,10831,0,0),P382L10831S0O0.box),((382,10831,1,0),P382L10831S1O0.box),((382,10839,0,0),P382L10839S0O0.box),((382,10839,1,0),P382L10839S1O0.box),((382,10857,4,0),P382L10857S4O0.box),((382,10857,5,0),P382L10857S5O0.box),((382,10910,0,0),P382L10910S0O0.box),((382,11418,6,0),P382L11418S6O0.box),((382,11790,0,0),P382L11790S0O0.box),((382,12466,0,0),P382L12466S0O0.box),((382,12593,0,0),P382L12593S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L10750S5O0 : source (382,10750,5,0) = some P382L10750S5O0.box := by decide +kernel
theorem sourceP382L10784S0O0 : source (382,10784,0,0) = some P382L10784S0O0.box := by decide +kernel
theorem sourceP382L10807S0O0 : source (382,10807,0,0) = some P382L10807S0O0.box := by decide +kernel
theorem sourceP382L10807S1O0 : source (382,10807,1,0) = some P382L10807S1O0.box := by decide +kernel
theorem sourceP382L10807S2O0 : source (382,10807,2,0) = some P382L10807S2O0.box := by decide +kernel
theorem sourceP382L10831S0O0 : source (382,10831,0,0) = some P382L10831S0O0.box := by decide +kernel
theorem sourceP382L10831S1O0 : source (382,10831,1,0) = some P382L10831S1O0.box := by decide +kernel
theorem sourceP382L10839S0O0 : source (382,10839,0,0) = some P382L10839S0O0.box := by decide +kernel
theorem sourceP382L10839S1O0 : source (382,10839,1,0) = some P382L10839S1O0.box := by decide +kernel
theorem sourceP382L10857S4O0 : source (382,10857,4,0) = some P382L10857S4O0.box := by decide +kernel
theorem sourceP382L10857S5O0 : source (382,10857,5,0) = some P382L10857S5O0.box := by decide +kernel
theorem sourceP382L10910S0O0 : source (382,10910,0,0) = some P382L10910S0O0.box := by decide +kernel
theorem sourceP382L11418S6O0 : source (382,11418,6,0) = some P382L11418S6O0.box := by decide +kernel
theorem sourceP382L11790S0O0 : source (382,11790,0,0) = some P382L11790S0O0.box := by decide +kernel
theorem sourceP382L12466S0O0 : source (382,12466,0,0) = some P382L12466S0O0.box := by decide +kernel
theorem sourceP382L12593S0O0 : source (382,12593,0,0) = some P382L12593S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,10750,5,0) ∨ k = (382,10784,0,0) ∨ k = (382,10807,0,0) ∨ k = (382,10807,1,0) ∨ k = (382,10807,2,0) ∨ k = (382,10831,0,0) ∨ k = (382,10831,1,0) ∨ k = (382,10839,0,0) ∨ k = (382,10839,1,0) ∨ k = (382,10857,4,0) ∨ k = (382,10857,5,0) ∨ k = (382,10910,0,0) ∨ k = (382,11418,6,0) ∨ k = (382,11790,0,0) ∨ k = (382,12466,0,0) ∨ k = (382,12593,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L10750S5O0.box = b := Option.some.inj (sourceP382L10750S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0023.rowP382L10750S5O0 p w inside
  · subst k
    have same : P382L10784S0O0.box = b := Option.some.inj (sourceP382L10784S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0023.rowP382L10784S0O0 p w inside
  · subst k
    have same : P382L10807S0O0.box = b := Option.some.inj (sourceP382L10807S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0023.rowP382L10807S0O0 p w inside
  · subst k
    have same : P382L10807S1O0.box = b := Option.some.inj (sourceP382L10807S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0023.rowP382L10807S1O0 p w inside
  · subst k
    have same : P382L10807S2O0.box = b := Option.some.inj (sourceP382L10807S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0023.rowP382L10807S2O0 p w inside
  · subst k
    have same : P382L10831S0O0.box = b := Option.some.inj (sourceP382L10831S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0023.rowP382L10831S0O0 p w inside
  · subst k
    have same : P382L10831S1O0.box = b := Option.some.inj (sourceP382L10831S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0023.rowP382L10831S1O0 p w inside
  · subst k
    have same : P382L10839S0O0.box = b := Option.some.inj (sourceP382L10839S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0023.rowP382L10839S0O0 p w inside
  · subst k
    have same : P382L10839S1O0.box = b := Option.some.inj (sourceP382L10839S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0023.rowP382L10839S1O0 p w inside
  · subst k
    have same : P382L10857S4O0.box = b := Option.some.inj (sourceP382L10857S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0023.rowP382L10857S4O0 p w inside
  · subst k
    have same : P382L10857S5O0.box = b := Option.some.inj (sourceP382L10857S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0023.rowP382L10857S5O0 p w inside
  · subst k
    have same : P382L10910S0O0.box = b := Option.some.inj (sourceP382L10910S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0023.rowP382L10910S0O0 p w inside
  · subst k
    have same : P382L11418S6O0.box = b := Option.some.inj (sourceP382L11418S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0023.rowP382L11418S6O0 p w inside
  · subst k
    have same : P382L11790S0O0.box = b := Option.some.inj (sourceP382L11790S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0023.rowP382L11790S0O0 p w inside
  · subst k
    have same : P382L12466S0O0.box = b := Option.some.inj (sourceP382L12466S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0023.rowP382L12466S0O0 p w inside
  · subst k
    have same : P382L12593S0O0.box = b := Option.some.inj (sourceP382L12593S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0023.rowP382L12593S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0023
