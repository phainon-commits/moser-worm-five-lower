import Cloud.Route.Crop.AppliedLinksPart0270Block0022
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0022
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,8053,0,0),P270L8053S0O0.box),((270,8054,0,0),P270L8054S0O0.box),((270,8055,0,0),P270L8055S0O0.box),((270,8055,1,0),P270L8055S1O0.box),((270,8055,6,0),P270L8055S6O0.box),((270,8055,7,0),P270L8055S7O0.box),((270,8058,0,0),P270L8058S0O0.box),((270,8058,4,0),P270L8058S4O0.box),((270,8076,0,0),P270L8076S0O0.box),((270,8076,1,0),P270L8076S1O0.box),((270,8076,2,0),P270L8076S2O0.box),((270,8109,0,0),P270L8109S0O0.box),((270,8109,1,0),P270L8109S1O0.box),((270,8109,14,0),P270L8109S14O0.box),((270,8109,16,0),P270L8109S16O0.box),((270,8109,17,0),P270L8109S17O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L8053S0O0 : source (270,8053,0,0) = some P270L8053S0O0.box := by decide +kernel
theorem sourceP270L8054S0O0 : source (270,8054,0,0) = some P270L8054S0O0.box := by decide +kernel
theorem sourceP270L8055S0O0 : source (270,8055,0,0) = some P270L8055S0O0.box := by decide +kernel
theorem sourceP270L8055S1O0 : source (270,8055,1,0) = some P270L8055S1O0.box := by decide +kernel
theorem sourceP270L8055S6O0 : source (270,8055,6,0) = some P270L8055S6O0.box := by decide +kernel
theorem sourceP270L8055S7O0 : source (270,8055,7,0) = some P270L8055S7O0.box := by decide +kernel
theorem sourceP270L8058S0O0 : source (270,8058,0,0) = some P270L8058S0O0.box := by decide +kernel
theorem sourceP270L8058S4O0 : source (270,8058,4,0) = some P270L8058S4O0.box := by decide +kernel
theorem sourceP270L8076S0O0 : source (270,8076,0,0) = some P270L8076S0O0.box := by decide +kernel
theorem sourceP270L8076S1O0 : source (270,8076,1,0) = some P270L8076S1O0.box := by decide +kernel
theorem sourceP270L8076S2O0 : source (270,8076,2,0) = some P270L8076S2O0.box := by decide +kernel
theorem sourceP270L8109S0O0 : source (270,8109,0,0) = some P270L8109S0O0.box := by decide +kernel
theorem sourceP270L8109S1O0 : source (270,8109,1,0) = some P270L8109S1O0.box := by decide +kernel
theorem sourceP270L8109S14O0 : source (270,8109,14,0) = some P270L8109S14O0.box := by decide +kernel
theorem sourceP270L8109S16O0 : source (270,8109,16,0) = some P270L8109S16O0.box := by decide +kernel
theorem sourceP270L8109S17O0 : source (270,8109,17,0) = some P270L8109S17O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,8053,0,0) ∨ k = (270,8054,0,0) ∨ k = (270,8055,0,0) ∨ k = (270,8055,1,0) ∨ k = (270,8055,6,0) ∨ k = (270,8055,7,0) ∨ k = (270,8058,0,0) ∨ k = (270,8058,4,0) ∨ k = (270,8076,0,0) ∨ k = (270,8076,1,0) ∨ k = (270,8076,2,0) ∨ k = (270,8109,0,0) ∨ k = (270,8109,1,0) ∨ k = (270,8109,14,0) ∨ k = (270,8109,16,0) ∨ k = (270,8109,17,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L8053S0O0.box = b := Option.some.inj (sourceP270L8053S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0022.rowP270L8053S0O0 p w inside
  · subst k
    have same : P270L8054S0O0.box = b := Option.some.inj (sourceP270L8054S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0022.rowP270L8054S0O0 p w inside
  · subst k
    have same : P270L8055S0O0.box = b := Option.some.inj (sourceP270L8055S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0022.rowP270L8055S0O0 p w inside
  · subst k
    have same : P270L8055S1O0.box = b := Option.some.inj (sourceP270L8055S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0022.rowP270L8055S1O0 p w inside
  · subst k
    have same : P270L8055S6O0.box = b := Option.some.inj (sourceP270L8055S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0022.rowP270L8055S6O0 p w inside
  · subst k
    have same : P270L8055S7O0.box = b := Option.some.inj (sourceP270L8055S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0022.rowP270L8055S7O0 p w inside
  · subst k
    have same : P270L8058S0O0.box = b := Option.some.inj (sourceP270L8058S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0022.rowP270L8058S0O0 p w inside
  · subst k
    have same : P270L8058S4O0.box = b := Option.some.inj (sourceP270L8058S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0022.rowP270L8058S4O0 p w inside
  · subst k
    have same : P270L8076S0O0.box = b := Option.some.inj (sourceP270L8076S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0022.rowP270L8076S0O0 p w inside
  · subst k
    have same : P270L8076S1O0.box = b := Option.some.inj (sourceP270L8076S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0022.rowP270L8076S1O0 p w inside
  · subst k
    have same : P270L8076S2O0.box = b := Option.some.inj (sourceP270L8076S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0022.rowP270L8076S2O0 p w inside
  · subst k
    have same : P270L8109S0O0.box = b := Option.some.inj (sourceP270L8109S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0022.rowP270L8109S0O0 p w inside
  · subst k
    have same : P270L8109S1O0.box = b := Option.some.inj (sourceP270L8109S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0022.rowP270L8109S1O0 p w inside
  · subst k
    have same : P270L8109S14O0.box = b := Option.some.inj (sourceP270L8109S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0022.rowP270L8109S14O0 p w inside
  · subst k
    have same : P270L8109S16O0.box = b := Option.some.inj (sourceP270L8109S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0022.rowP270L8109S16O0 p w inside
  · subst k
    have same : P270L8109S17O0.box = b := Option.some.inj (sourceP270L8109S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0022.rowP270L8109S17O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0022
