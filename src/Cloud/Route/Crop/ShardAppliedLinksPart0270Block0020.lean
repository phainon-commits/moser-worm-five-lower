import Cloud.Route.Crop.AppliedLinksPart0270Block0020
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0020
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,7988,7,0),P270L7988S7O0.box),((270,7988,9,0),P270L7988S9O0.box),((270,7988,16,0),P270L7988S16O0.box),((270,7999,0,0),P270L7999S0O0.box),((270,7999,5,0),P270L7999S5O0.box),((270,8002,6,0),P270L8002S6O0.box),((270,8003,6,0),P270L8003S6O0.box),((270,8003,8,0),P270L8003S8O0.box),((270,8005,5,0),P270L8005S5O0.box),((270,8005,6,0),P270L8005S6O0.box),((270,8005,7,0),P270L8005S7O0.box),((270,8020,0,0),P270L8020S0O0.box),((270,8020,1,0),P270L8020S1O0.box),((270,8020,2,0),P270L8020S2O0.box),((270,8020,5,0),P270L8020S5O0.box),((270,8022,1,0),P270L8022S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L7988S7O0 : source (270,7988,7,0) = some P270L7988S7O0.box := by decide +kernel
theorem sourceP270L7988S9O0 : source (270,7988,9,0) = some P270L7988S9O0.box := by decide +kernel
theorem sourceP270L7988S16O0 : source (270,7988,16,0) = some P270L7988S16O0.box := by decide +kernel
theorem sourceP270L7999S0O0 : source (270,7999,0,0) = some P270L7999S0O0.box := by decide +kernel
theorem sourceP270L7999S5O0 : source (270,7999,5,0) = some P270L7999S5O0.box := by decide +kernel
theorem sourceP270L8002S6O0 : source (270,8002,6,0) = some P270L8002S6O0.box := by decide +kernel
theorem sourceP270L8003S6O0 : source (270,8003,6,0) = some P270L8003S6O0.box := by decide +kernel
theorem sourceP270L8003S8O0 : source (270,8003,8,0) = some P270L8003S8O0.box := by decide +kernel
theorem sourceP270L8005S5O0 : source (270,8005,5,0) = some P270L8005S5O0.box := by decide +kernel
theorem sourceP270L8005S6O0 : source (270,8005,6,0) = some P270L8005S6O0.box := by decide +kernel
theorem sourceP270L8005S7O0 : source (270,8005,7,0) = some P270L8005S7O0.box := by decide +kernel
theorem sourceP270L8020S0O0 : source (270,8020,0,0) = some P270L8020S0O0.box := by decide +kernel
theorem sourceP270L8020S1O0 : source (270,8020,1,0) = some P270L8020S1O0.box := by decide +kernel
theorem sourceP270L8020S2O0 : source (270,8020,2,0) = some P270L8020S2O0.box := by decide +kernel
theorem sourceP270L8020S5O0 : source (270,8020,5,0) = some P270L8020S5O0.box := by decide +kernel
theorem sourceP270L8022S1O0 : source (270,8022,1,0) = some P270L8022S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,7988,7,0) ∨ k = (270,7988,9,0) ∨ k = (270,7988,16,0) ∨ k = (270,7999,0,0) ∨ k = (270,7999,5,0) ∨ k = (270,8002,6,0) ∨ k = (270,8003,6,0) ∨ k = (270,8003,8,0) ∨ k = (270,8005,5,0) ∨ k = (270,8005,6,0) ∨ k = (270,8005,7,0) ∨ k = (270,8020,0,0) ∨ k = (270,8020,1,0) ∨ k = (270,8020,2,0) ∨ k = (270,8020,5,0) ∨ k = (270,8022,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L7988S7O0.box = b := Option.some.inj (sourceP270L7988S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0020.rowP270L7988S7O0 p w inside
  · subst k
    have same : P270L7988S9O0.box = b := Option.some.inj (sourceP270L7988S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0020.rowP270L7988S9O0 p w inside
  · subst k
    have same : P270L7988S16O0.box = b := Option.some.inj (sourceP270L7988S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0020.rowP270L7988S16O0 p w inside
  · subst k
    have same : P270L7999S0O0.box = b := Option.some.inj (sourceP270L7999S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0020.rowP270L7999S0O0 p w inside
  · subst k
    have same : P270L7999S5O0.box = b := Option.some.inj (sourceP270L7999S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0020.rowP270L7999S5O0 p w inside
  · subst k
    have same : P270L8002S6O0.box = b := Option.some.inj (sourceP270L8002S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0020.rowP270L8002S6O0 p w inside
  · subst k
    have same : P270L8003S6O0.box = b := Option.some.inj (sourceP270L8003S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0020.rowP270L8003S6O0 p w inside
  · subst k
    have same : P270L8003S8O0.box = b := Option.some.inj (sourceP270L8003S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0020.rowP270L8003S8O0 p w inside
  · subst k
    have same : P270L8005S5O0.box = b := Option.some.inj (sourceP270L8005S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0020.rowP270L8005S5O0 p w inside
  · subst k
    have same : P270L8005S6O0.box = b := Option.some.inj (sourceP270L8005S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0020.rowP270L8005S6O0 p w inside
  · subst k
    have same : P270L8005S7O0.box = b := Option.some.inj (sourceP270L8005S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0020.rowP270L8005S7O0 p w inside
  · subst k
    have same : P270L8020S0O0.box = b := Option.some.inj (sourceP270L8020S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0020.rowP270L8020S0O0 p w inside
  · subst k
    have same : P270L8020S1O0.box = b := Option.some.inj (sourceP270L8020S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0020.rowP270L8020S1O0 p w inside
  · subst k
    have same : P270L8020S2O0.box = b := Option.some.inj (sourceP270L8020S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0020.rowP270L8020S2O0 p w inside
  · subst k
    have same : P270L8020S5O0.box = b := Option.some.inj (sourceP270L8020S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0020.rowP270L8020S5O0 p w inside
  · subst k
    have same : P270L8022S1O0.box = b := Option.some.inj (sourceP270L8022S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0020.rowP270L8022S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0020
