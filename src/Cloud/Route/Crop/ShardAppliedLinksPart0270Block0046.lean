import Cloud.Route.Crop.AppliedLinksPart0270Block0046
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0046
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,9989,10,0),P270L9989S10O0.box),((270,9991,1,0),P270L9991S1O0.box),((270,9991,5,0),P270L9991S5O0.box),((270,10013,4,0),P270L10013S4O0.box),((270,10013,5,0),P270L10013S5O0.box),((270,10013,7,0),P270L10013S7O0.box),((270,10013,8,0),P270L10013S8O0.box),((270,10062,0,0),P270L10062S0O0.box),((270,10062,1,0),P270L10062S1O0.box),((270,10062,4,0),P270L10062S4O0.box),((270,10062,5,0),P270L10062S5O0.box),((270,10062,8,0),P270L10062S8O0.box),((270,10064,1,0),P270L10064S1O0.box),((270,10064,5,0),P270L10064S5O0.box),((270,10064,8,0),P270L10064S8O0.box),((270,10064,10,0),P270L10064S10O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L9989S10O0 : source (270,9989,10,0) = some P270L9989S10O0.box := by decide +kernel
theorem sourceP270L9991S1O0 : source (270,9991,1,0) = some P270L9991S1O0.box := by decide +kernel
theorem sourceP270L9991S5O0 : source (270,9991,5,0) = some P270L9991S5O0.box := by decide +kernel
theorem sourceP270L10013S4O0 : source (270,10013,4,0) = some P270L10013S4O0.box := by decide +kernel
theorem sourceP270L10013S5O0 : source (270,10013,5,0) = some P270L10013S5O0.box := by decide +kernel
theorem sourceP270L10013S7O0 : source (270,10013,7,0) = some P270L10013S7O0.box := by decide +kernel
theorem sourceP270L10013S8O0 : source (270,10013,8,0) = some P270L10013S8O0.box := by decide +kernel
theorem sourceP270L10062S0O0 : source (270,10062,0,0) = some P270L10062S0O0.box := by decide +kernel
theorem sourceP270L10062S1O0 : source (270,10062,1,0) = some P270L10062S1O0.box := by decide +kernel
theorem sourceP270L10062S4O0 : source (270,10062,4,0) = some P270L10062S4O0.box := by decide +kernel
theorem sourceP270L10062S5O0 : source (270,10062,5,0) = some P270L10062S5O0.box := by decide +kernel
theorem sourceP270L10062S8O0 : source (270,10062,8,0) = some P270L10062S8O0.box := by decide +kernel
theorem sourceP270L10064S1O0 : source (270,10064,1,0) = some P270L10064S1O0.box := by decide +kernel
theorem sourceP270L10064S5O0 : source (270,10064,5,0) = some P270L10064S5O0.box := by decide +kernel
theorem sourceP270L10064S8O0 : source (270,10064,8,0) = some P270L10064S8O0.box := by decide +kernel
theorem sourceP270L10064S10O0 : source (270,10064,10,0) = some P270L10064S10O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,9989,10,0) ∨ k = (270,9991,1,0) ∨ k = (270,9991,5,0) ∨ k = (270,10013,4,0) ∨ k = (270,10013,5,0) ∨ k = (270,10013,7,0) ∨ k = (270,10013,8,0) ∨ k = (270,10062,0,0) ∨ k = (270,10062,1,0) ∨ k = (270,10062,4,0) ∨ k = (270,10062,5,0) ∨ k = (270,10062,8,0) ∨ k = (270,10064,1,0) ∨ k = (270,10064,5,0) ∨ k = (270,10064,8,0) ∨ k = (270,10064,10,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L9989S10O0.box = b := Option.some.inj (sourceP270L9989S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0046.rowP270L9989S10O0 p w inside
  · subst k
    have same : P270L9991S1O0.box = b := Option.some.inj (sourceP270L9991S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0046.rowP270L9991S1O0 p w inside
  · subst k
    have same : P270L9991S5O0.box = b := Option.some.inj (sourceP270L9991S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0046.rowP270L9991S5O0 p w inside
  · subst k
    have same : P270L10013S4O0.box = b := Option.some.inj (sourceP270L10013S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0046.rowP270L10013S4O0 p w inside
  · subst k
    have same : P270L10013S5O0.box = b := Option.some.inj (sourceP270L10013S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0046.rowP270L10013S5O0 p w inside
  · subst k
    have same : P270L10013S7O0.box = b := Option.some.inj (sourceP270L10013S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0046.rowP270L10013S7O0 p w inside
  · subst k
    have same : P270L10013S8O0.box = b := Option.some.inj (sourceP270L10013S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0046.rowP270L10013S8O0 p w inside
  · subst k
    have same : P270L10062S0O0.box = b := Option.some.inj (sourceP270L10062S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0046.rowP270L10062S0O0 p w inside
  · subst k
    have same : P270L10062S1O0.box = b := Option.some.inj (sourceP270L10062S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0046.rowP270L10062S1O0 p w inside
  · subst k
    have same : P270L10062S4O0.box = b := Option.some.inj (sourceP270L10062S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0046.rowP270L10062S4O0 p w inside
  · subst k
    have same : P270L10062S5O0.box = b := Option.some.inj (sourceP270L10062S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0046.rowP270L10062S5O0 p w inside
  · subst k
    have same : P270L10062S8O0.box = b := Option.some.inj (sourceP270L10062S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0046.rowP270L10062S8O0 p w inside
  · subst k
    have same : P270L10064S1O0.box = b := Option.some.inj (sourceP270L10064S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0046.rowP270L10064S1O0 p w inside
  · subst k
    have same : P270L10064S5O0.box = b := Option.some.inj (sourceP270L10064S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0046.rowP270L10064S5O0 p w inside
  · subst k
    have same : P270L10064S8O0.box = b := Option.some.inj (sourceP270L10064S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0046.rowP270L10064S8O0 p w inside
  · subst k
    have same : P270L10064S10O0.box = b := Option.some.inj (sourceP270L10064S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0046.rowP270L10064S10O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0046
