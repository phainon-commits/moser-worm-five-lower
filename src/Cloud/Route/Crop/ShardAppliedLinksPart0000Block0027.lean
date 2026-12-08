import Cloud.Route.Crop.AppliedLinksPart0000Block0027
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0027
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,10048,1,0),P0L10048S1O0.box),((0,10048,4,0),P0L10048S4O0.box),((0,10048,5,0),P0L10048S5O0.box),((0,10048,6,0),P0L10048S6O0.box),((0,10048,7,0),P0L10048S7O0.box),((0,10064,0,0),P0L10064S0O0.box),((0,10064,1,0),P0L10064S1O0.box),((0,10064,2,0),P0L10064S2O0.box),((0,10064,8,0),P0L10064S8O0.box),((0,10065,1,0),P0L10065S1O0.box),((0,10086,0,0),P0L10086S0O0.box),((0,10086,1,0),P0L10086S1O0.box),((0,10093,0,0),P0L10093S0O0.box),((0,10093,1,0),P0L10093S1O0.box),((0,10093,2,0),P0L10093S2O0.box),((0,10093,5,0),P0L10093S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L10048S1O0 : source (0,10048,1,0) = some P0L10048S1O0.box := by decide +kernel
theorem sourceP0L10048S4O0 : source (0,10048,4,0) = some P0L10048S4O0.box := by decide +kernel
theorem sourceP0L10048S5O0 : source (0,10048,5,0) = some P0L10048S5O0.box := by decide +kernel
theorem sourceP0L10048S6O0 : source (0,10048,6,0) = some P0L10048S6O0.box := by decide +kernel
theorem sourceP0L10048S7O0 : source (0,10048,7,0) = some P0L10048S7O0.box := by decide +kernel
theorem sourceP0L10064S0O0 : source (0,10064,0,0) = some P0L10064S0O0.box := by decide +kernel
theorem sourceP0L10064S1O0 : source (0,10064,1,0) = some P0L10064S1O0.box := by decide +kernel
theorem sourceP0L10064S2O0 : source (0,10064,2,0) = some P0L10064S2O0.box := by decide +kernel
theorem sourceP0L10064S8O0 : source (0,10064,8,0) = some P0L10064S8O0.box := by decide +kernel
theorem sourceP0L10065S1O0 : source (0,10065,1,0) = some P0L10065S1O0.box := by decide +kernel
theorem sourceP0L10086S0O0 : source (0,10086,0,0) = some P0L10086S0O0.box := by decide +kernel
theorem sourceP0L10086S1O0 : source (0,10086,1,0) = some P0L10086S1O0.box := by decide +kernel
theorem sourceP0L10093S0O0 : source (0,10093,0,0) = some P0L10093S0O0.box := by decide +kernel
theorem sourceP0L10093S1O0 : source (0,10093,1,0) = some P0L10093S1O0.box := by decide +kernel
theorem sourceP0L10093S2O0 : source (0,10093,2,0) = some P0L10093S2O0.box := by decide +kernel
theorem sourceP0L10093S5O0 : source (0,10093,5,0) = some P0L10093S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,10048,1,0) ∨ k = (0,10048,4,0) ∨ k = (0,10048,5,0) ∨ k = (0,10048,6,0) ∨ k = (0,10048,7,0) ∨ k = (0,10064,0,0) ∨ k = (0,10064,1,0) ∨ k = (0,10064,2,0) ∨ k = (0,10064,8,0) ∨ k = (0,10065,1,0) ∨ k = (0,10086,0,0) ∨ k = (0,10086,1,0) ∨ k = (0,10093,0,0) ∨ k = (0,10093,1,0) ∨ k = (0,10093,2,0) ∨ k = (0,10093,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L10048S1O0.box = b := Option.some.inj (sourceP0L10048S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0027.rowP0L10048S1O0 p w inside
  · subst k
    have same : P0L10048S4O0.box = b := Option.some.inj (sourceP0L10048S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0027.rowP0L10048S4O0 p w inside
  · subst k
    have same : P0L10048S5O0.box = b := Option.some.inj (sourceP0L10048S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0027.rowP0L10048S5O0 p w inside
  · subst k
    have same : P0L10048S6O0.box = b := Option.some.inj (sourceP0L10048S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0027.rowP0L10048S6O0 p w inside
  · subst k
    have same : P0L10048S7O0.box = b := Option.some.inj (sourceP0L10048S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0027.rowP0L10048S7O0 p w inside
  · subst k
    have same : P0L10064S0O0.box = b := Option.some.inj (sourceP0L10064S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0027.rowP0L10064S0O0 p w inside
  · subst k
    have same : P0L10064S1O0.box = b := Option.some.inj (sourceP0L10064S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0027.rowP0L10064S1O0 p w inside
  · subst k
    have same : P0L10064S2O0.box = b := Option.some.inj (sourceP0L10064S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0027.rowP0L10064S2O0 p w inside
  · subst k
    have same : P0L10064S8O0.box = b := Option.some.inj (sourceP0L10064S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0027.rowP0L10064S8O0 p w inside
  · subst k
    have same : P0L10065S1O0.box = b := Option.some.inj (sourceP0L10065S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0027.rowP0L10065S1O0 p w inside
  · subst k
    have same : P0L10086S0O0.box = b := Option.some.inj (sourceP0L10086S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0027.rowP0L10086S0O0 p w inside
  · subst k
    have same : P0L10086S1O0.box = b := Option.some.inj (sourceP0L10086S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0027.rowP0L10086S1O0 p w inside
  · subst k
    have same : P0L10093S0O0.box = b := Option.some.inj (sourceP0L10093S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0027.rowP0L10093S0O0 p w inside
  · subst k
    have same : P0L10093S1O0.box = b := Option.some.inj (sourceP0L10093S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0027.rowP0L10093S1O0 p w inside
  · subst k
    have same : P0L10093S2O0.box = b := Option.some.inj (sourceP0L10093S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0027.rowP0L10093S2O0 p w inside
  · subst k
    have same : P0L10093S5O0.box = b := Option.some.inj (sourceP0L10093S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0027.rowP0L10093S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0027
