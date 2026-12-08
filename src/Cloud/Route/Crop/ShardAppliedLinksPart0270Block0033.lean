import Cloud.Route.Crop.AppliedLinksPart0270Block0033
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0033
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,8533,4,0),P270L8533S4O0.box),((270,8545,0,0),P270L8545S0O0.box),((270,8552,0,0),P270L8552S0O0.box),((270,8552,1,0),P270L8552S1O0.box),((270,8552,2,0),P270L8552S2O0.box),((270,8552,5,0),P270L8552S5O0.box),((270,8552,7,0),P270L8552S7O0.box),((270,8554,0,0),P270L8554S0O0.box),((270,8554,1,0),P270L8554S1O0.box),((270,8554,5,0),P270L8554S5O0.box),((270,8554,17,0),P270L8554S17O0.box),((270,8555,0,0),P270L8555S0O0.box),((270,8555,1,0),P270L8555S1O0.box),((270,8555,5,0),P270L8555S5O0.box),((270,8555,6,0),P270L8555S6O0.box),((270,8555,15,0),P270L8555S15O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L8533S4O0 : source (270,8533,4,0) = some P270L8533S4O0.box := by decide +kernel
theorem sourceP270L8545S0O0 : source (270,8545,0,0) = some P270L8545S0O0.box := by decide +kernel
theorem sourceP270L8552S0O0 : source (270,8552,0,0) = some P270L8552S0O0.box := by decide +kernel
theorem sourceP270L8552S1O0 : source (270,8552,1,0) = some P270L8552S1O0.box := by decide +kernel
theorem sourceP270L8552S2O0 : source (270,8552,2,0) = some P270L8552S2O0.box := by decide +kernel
theorem sourceP270L8552S5O0 : source (270,8552,5,0) = some P270L8552S5O0.box := by decide +kernel
theorem sourceP270L8552S7O0 : source (270,8552,7,0) = some P270L8552S7O0.box := by decide +kernel
theorem sourceP270L8554S0O0 : source (270,8554,0,0) = some P270L8554S0O0.box := by decide +kernel
theorem sourceP270L8554S1O0 : source (270,8554,1,0) = some P270L8554S1O0.box := by decide +kernel
theorem sourceP270L8554S5O0 : source (270,8554,5,0) = some P270L8554S5O0.box := by decide +kernel
theorem sourceP270L8554S17O0 : source (270,8554,17,0) = some P270L8554S17O0.box := by decide +kernel
theorem sourceP270L8555S0O0 : source (270,8555,0,0) = some P270L8555S0O0.box := by decide +kernel
theorem sourceP270L8555S1O0 : source (270,8555,1,0) = some P270L8555S1O0.box := by decide +kernel
theorem sourceP270L8555S5O0 : source (270,8555,5,0) = some P270L8555S5O0.box := by decide +kernel
theorem sourceP270L8555S6O0 : source (270,8555,6,0) = some P270L8555S6O0.box := by decide +kernel
theorem sourceP270L8555S15O0 : source (270,8555,15,0) = some P270L8555S15O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,8533,4,0) ∨ k = (270,8545,0,0) ∨ k = (270,8552,0,0) ∨ k = (270,8552,1,0) ∨ k = (270,8552,2,0) ∨ k = (270,8552,5,0) ∨ k = (270,8552,7,0) ∨ k = (270,8554,0,0) ∨ k = (270,8554,1,0) ∨ k = (270,8554,5,0) ∨ k = (270,8554,17,0) ∨ k = (270,8555,0,0) ∨ k = (270,8555,1,0) ∨ k = (270,8555,5,0) ∨ k = (270,8555,6,0) ∨ k = (270,8555,15,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L8533S4O0.box = b := Option.some.inj (sourceP270L8533S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0033.rowP270L8533S4O0 p w inside
  · subst k
    have same : P270L8545S0O0.box = b := Option.some.inj (sourceP270L8545S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0033.rowP270L8545S0O0 p w inside
  · subst k
    have same : P270L8552S0O0.box = b := Option.some.inj (sourceP270L8552S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0033.rowP270L8552S0O0 p w inside
  · subst k
    have same : P270L8552S1O0.box = b := Option.some.inj (sourceP270L8552S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0033.rowP270L8552S1O0 p w inside
  · subst k
    have same : P270L8552S2O0.box = b := Option.some.inj (sourceP270L8552S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0033.rowP270L8552S2O0 p w inside
  · subst k
    have same : P270L8552S5O0.box = b := Option.some.inj (sourceP270L8552S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0033.rowP270L8552S5O0 p w inside
  · subst k
    have same : P270L8552S7O0.box = b := Option.some.inj (sourceP270L8552S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0033.rowP270L8552S7O0 p w inside
  · subst k
    have same : P270L8554S0O0.box = b := Option.some.inj (sourceP270L8554S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0033.rowP270L8554S0O0 p w inside
  · subst k
    have same : P270L8554S1O0.box = b := Option.some.inj (sourceP270L8554S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0033.rowP270L8554S1O0 p w inside
  · subst k
    have same : P270L8554S5O0.box = b := Option.some.inj (sourceP270L8554S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0033.rowP270L8554S5O0 p w inside
  · subst k
    have same : P270L8554S17O0.box = b := Option.some.inj (sourceP270L8554S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0033.rowP270L8554S17O0 p w inside
  · subst k
    have same : P270L8555S0O0.box = b := Option.some.inj (sourceP270L8555S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0033.rowP270L8555S0O0 p w inside
  · subst k
    have same : P270L8555S1O0.box = b := Option.some.inj (sourceP270L8555S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0033.rowP270L8555S1O0 p w inside
  · subst k
    have same : P270L8555S5O0.box = b := Option.some.inj (sourceP270L8555S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0033.rowP270L8555S5O0 p w inside
  · subst k
    have same : P270L8555S6O0.box = b := Option.some.inj (sourceP270L8555S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0033.rowP270L8555S6O0 p w inside
  · subst k
    have same : P270L8555S15O0.box = b := Option.some.inj (sourceP270L8555S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0033.rowP270L8555S15O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0033
