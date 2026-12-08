import Cloud.Route.Crop.AppliedLinksPart0270Block0028
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0028
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,8439,0,0),P270L8439S0O0.box),((270,8444,0,0),P270L8444S0O0.box),((270,8459,2,0),P270L8459S2O0.box),((270,8459,15,0),P270L8459S15O0.box),((270,8459,18,0),P270L8459S18O0.box),((270,8459,21,0),P270L8459S21O0.box),((270,8469,2,0),P270L8469S2O0.box),((270,8471,0,0),P270L8471S0O0.box),((270,8471,1,0),P270L8471S1O0.box),((270,8471,5,0),P270L8471S5O0.box),((270,8472,0,0),P270L8472S0O0.box),((270,8472,1,0),P270L8472S1O0.box),((270,8475,0,0),P270L8475S0O0.box),((270,8475,1,0),P270L8475S1O0.box),((270,8475,5,0),P270L8475S5O0.box),((270,8476,0,0),P270L8476S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L8439S0O0 : source (270,8439,0,0) = some P270L8439S0O0.box := by decide +kernel
theorem sourceP270L8444S0O0 : source (270,8444,0,0) = some P270L8444S0O0.box := by decide +kernel
theorem sourceP270L8459S2O0 : source (270,8459,2,0) = some P270L8459S2O0.box := by decide +kernel
theorem sourceP270L8459S15O0 : source (270,8459,15,0) = some P270L8459S15O0.box := by decide +kernel
theorem sourceP270L8459S18O0 : source (270,8459,18,0) = some P270L8459S18O0.box := by decide +kernel
theorem sourceP270L8459S21O0 : source (270,8459,21,0) = some P270L8459S21O0.box := by decide +kernel
theorem sourceP270L8469S2O0 : source (270,8469,2,0) = some P270L8469S2O0.box := by decide +kernel
theorem sourceP270L8471S0O0 : source (270,8471,0,0) = some P270L8471S0O0.box := by decide +kernel
theorem sourceP270L8471S1O0 : source (270,8471,1,0) = some P270L8471S1O0.box := by decide +kernel
theorem sourceP270L8471S5O0 : source (270,8471,5,0) = some P270L8471S5O0.box := by decide +kernel
theorem sourceP270L8472S0O0 : source (270,8472,0,0) = some P270L8472S0O0.box := by decide +kernel
theorem sourceP270L8472S1O0 : source (270,8472,1,0) = some P270L8472S1O0.box := by decide +kernel
theorem sourceP270L8475S0O0 : source (270,8475,0,0) = some P270L8475S0O0.box := by decide +kernel
theorem sourceP270L8475S1O0 : source (270,8475,1,0) = some P270L8475S1O0.box := by decide +kernel
theorem sourceP270L8475S5O0 : source (270,8475,5,0) = some P270L8475S5O0.box := by decide +kernel
theorem sourceP270L8476S0O0 : source (270,8476,0,0) = some P270L8476S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,8439,0,0) ∨ k = (270,8444,0,0) ∨ k = (270,8459,2,0) ∨ k = (270,8459,15,0) ∨ k = (270,8459,18,0) ∨ k = (270,8459,21,0) ∨ k = (270,8469,2,0) ∨ k = (270,8471,0,0) ∨ k = (270,8471,1,0) ∨ k = (270,8471,5,0) ∨ k = (270,8472,0,0) ∨ k = (270,8472,1,0) ∨ k = (270,8475,0,0) ∨ k = (270,8475,1,0) ∨ k = (270,8475,5,0) ∨ k = (270,8476,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L8439S0O0.box = b := Option.some.inj (sourceP270L8439S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0028.rowP270L8439S0O0 p w inside
  · subst k
    have same : P270L8444S0O0.box = b := Option.some.inj (sourceP270L8444S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0028.rowP270L8444S0O0 p w inside
  · subst k
    have same : P270L8459S2O0.box = b := Option.some.inj (sourceP270L8459S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0028.rowP270L8459S2O0 p w inside
  · subst k
    have same : P270L8459S15O0.box = b := Option.some.inj (sourceP270L8459S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0028.rowP270L8459S15O0 p w inside
  · subst k
    have same : P270L8459S18O0.box = b := Option.some.inj (sourceP270L8459S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0028.rowP270L8459S18O0 p w inside
  · subst k
    have same : P270L8459S21O0.box = b := Option.some.inj (sourceP270L8459S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0028.rowP270L8459S21O0 p w inside
  · subst k
    have same : P270L8469S2O0.box = b := Option.some.inj (sourceP270L8469S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0028.rowP270L8469S2O0 p w inside
  · subst k
    have same : P270L8471S0O0.box = b := Option.some.inj (sourceP270L8471S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0028.rowP270L8471S0O0 p w inside
  · subst k
    have same : P270L8471S1O0.box = b := Option.some.inj (sourceP270L8471S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0028.rowP270L8471S1O0 p w inside
  · subst k
    have same : P270L8471S5O0.box = b := Option.some.inj (sourceP270L8471S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0028.rowP270L8471S5O0 p w inside
  · subst k
    have same : P270L8472S0O0.box = b := Option.some.inj (sourceP270L8472S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0028.rowP270L8472S0O0 p w inside
  · subst k
    have same : P270L8472S1O0.box = b := Option.some.inj (sourceP270L8472S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0028.rowP270L8472S1O0 p w inside
  · subst k
    have same : P270L8475S0O0.box = b := Option.some.inj (sourceP270L8475S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0028.rowP270L8475S0O0 p w inside
  · subst k
    have same : P270L8475S1O0.box = b := Option.some.inj (sourceP270L8475S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0028.rowP270L8475S1O0 p w inside
  · subst k
    have same : P270L8475S5O0.box = b := Option.some.inj (sourceP270L8475S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0028.rowP270L8475S5O0 p w inside
  · subst k
    have same : P270L8476S0O0.box = b := Option.some.inj (sourceP270L8476S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0028.rowP270L8476S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0028
