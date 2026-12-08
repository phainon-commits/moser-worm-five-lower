import Cloud.Route.Crop.AppliedLinksPart0638Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0638Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((638,3329,1,0),P638L3329S1O0.box),((638,3329,2,0),P638L3329S2O0.box),((638,3330,4,0),P638L3330S4O0.box),((638,3330,5,0),P638L3330S5O0.box),((638,3330,6,0),P638L3330S6O0.box),((638,3330,7,0),P638L3330S7O0.box),((638,3330,8,0),P638L3330S8O0.box),((638,3330,10,0),P638L3330S10O0.box),((638,3330,12,0),P638L3330S12O0.box),((638,3330,14,0),P638L3330S14O0.box),((638,3330,26,0),P638L3330S26O0.box),((638,3330,29,0),P638L3330S29O0.box),((638,3330,36,0),P638L3330S36O0.box),((638,3471,1,0),P638L3471S1O0.box),((638,3482,0,0),P638L3482S0O0.box),((638,3491,0,0),P638L3491S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP638L3329S1O0 : source (638,3329,1,0) = some P638L3329S1O0.box := by decide +kernel
theorem sourceP638L3329S2O0 : source (638,3329,2,0) = some P638L3329S2O0.box := by decide +kernel
theorem sourceP638L3330S4O0 : source (638,3330,4,0) = some P638L3330S4O0.box := by decide +kernel
theorem sourceP638L3330S5O0 : source (638,3330,5,0) = some P638L3330S5O0.box := by decide +kernel
theorem sourceP638L3330S6O0 : source (638,3330,6,0) = some P638L3330S6O0.box := by decide +kernel
theorem sourceP638L3330S7O0 : source (638,3330,7,0) = some P638L3330S7O0.box := by decide +kernel
theorem sourceP638L3330S8O0 : source (638,3330,8,0) = some P638L3330S8O0.box := by decide +kernel
theorem sourceP638L3330S10O0 : source (638,3330,10,0) = some P638L3330S10O0.box := by decide +kernel
theorem sourceP638L3330S12O0 : source (638,3330,12,0) = some P638L3330S12O0.box := by decide +kernel
theorem sourceP638L3330S14O0 : source (638,3330,14,0) = some P638L3330S14O0.box := by decide +kernel
theorem sourceP638L3330S26O0 : source (638,3330,26,0) = some P638L3330S26O0.box := by decide +kernel
theorem sourceP638L3330S29O0 : source (638,3330,29,0) = some P638L3330S29O0.box := by decide +kernel
theorem sourceP638L3330S36O0 : source (638,3330,36,0) = some P638L3330S36O0.box := by decide +kernel
theorem sourceP638L3471S1O0 : source (638,3471,1,0) = some P638L3471S1O0.box := by decide +kernel
theorem sourceP638L3482S0O0 : source (638,3482,0,0) = some P638L3482S0O0.box := by decide +kernel
theorem sourceP638L3491S0O0 : source (638,3491,0,0) = some P638L3491S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (638,3329,1,0) ∨ k = (638,3329,2,0) ∨ k = (638,3330,4,0) ∨ k = (638,3330,5,0) ∨ k = (638,3330,6,0) ∨ k = (638,3330,7,0) ∨ k = (638,3330,8,0) ∨ k = (638,3330,10,0) ∨ k = (638,3330,12,0) ∨ k = (638,3330,14,0) ∨ k = (638,3330,26,0) ∨ k = (638,3330,29,0) ∨ k = (638,3330,36,0) ∨ k = (638,3471,1,0) ∨ k = (638,3482,0,0) ∨ k = (638,3491,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0638.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P638L3329S1O0.box = b := Option.some.inj (sourceP638L3329S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0004.rowP638L3329S1O0 p w inside
  · subst k
    have same : P638L3329S2O0.box = b := Option.some.inj (sourceP638L3329S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0004.rowP638L3329S2O0 p w inside
  · subst k
    have same : P638L3330S4O0.box = b := Option.some.inj (sourceP638L3330S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0004.rowP638L3330S4O0 p w inside
  · subst k
    have same : P638L3330S5O0.box = b := Option.some.inj (sourceP638L3330S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0004.rowP638L3330S5O0 p w inside
  · subst k
    have same : P638L3330S6O0.box = b := Option.some.inj (sourceP638L3330S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0004.rowP638L3330S6O0 p w inside
  · subst k
    have same : P638L3330S7O0.box = b := Option.some.inj (sourceP638L3330S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0004.rowP638L3330S7O0 p w inside
  · subst k
    have same : P638L3330S8O0.box = b := Option.some.inj (sourceP638L3330S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0004.rowP638L3330S8O0 p w inside
  · subst k
    have same : P638L3330S10O0.box = b := Option.some.inj (sourceP638L3330S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0004.rowP638L3330S10O0 p w inside
  · subst k
    have same : P638L3330S12O0.box = b := Option.some.inj (sourceP638L3330S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0004.rowP638L3330S12O0 p w inside
  · subst k
    have same : P638L3330S14O0.box = b := Option.some.inj (sourceP638L3330S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0004.rowP638L3330S14O0 p w inside
  · subst k
    have same : P638L3330S26O0.box = b := Option.some.inj (sourceP638L3330S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0004.rowP638L3330S26O0 p w inside
  · subst k
    have same : P638L3330S29O0.box = b := Option.some.inj (sourceP638L3330S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0004.rowP638L3330S29O0 p w inside
  · subst k
    have same : P638L3330S36O0.box = b := Option.some.inj (sourceP638L3330S36O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0004.rowP638L3330S36O0 p w inside
  · subst k
    have same : P638L3471S1O0.box = b := Option.some.inj (sourceP638L3471S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0004.rowP638L3471S1O0 p w inside
  · subst k
    have same : P638L3482S0O0.box = b := Option.some.inj (sourceP638L3482S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0004.rowP638L3482S0O0 p w inside
  · subst k
    have same : P638L3491S0O0.box = b := Option.some.inj (sourceP638L3491S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0004.rowP638L3491S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0638Block0004
