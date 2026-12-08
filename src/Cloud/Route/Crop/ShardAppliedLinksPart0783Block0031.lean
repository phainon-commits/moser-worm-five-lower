import Cloud.Route.Crop.AppliedLinksPart0783Block0031
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0031
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,3601,4,0),P783L3601S4O0.box),((783,3601,6,0),P783L3601S6O0.box),((783,3601,9,0),P783L3601S9O0.box),((783,3601,11,0),P783L3601S11O0.box),((783,3601,12,0),P783L3601S12O0.box),((783,3601,13,0),P783L3601S13O0.box),((783,3605,1,0),P783L3605S1O0.box),((783,3625,0,0),P783L3625S0O0.box),((783,3625,1,0),P783L3625S1O0.box),((783,3625,2,0),P783L3625S2O0.box),((783,3686,0,0),P783L3686S0O0.box),((783,3686,1,0),P783L3686S1O0.box),((783,3686,2,0),P783L3686S2O0.box),((783,3686,4,0),P783L3686S4O0.box),((783,3686,6,0),P783L3686S6O0.box),((783,3701,0,0),P783L3701S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L3601S4O0 : source (783,3601,4,0) = some P783L3601S4O0.box := by decide +kernel
theorem sourceP783L3601S6O0 : source (783,3601,6,0) = some P783L3601S6O0.box := by decide +kernel
theorem sourceP783L3601S9O0 : source (783,3601,9,0) = some P783L3601S9O0.box := by decide +kernel
theorem sourceP783L3601S11O0 : source (783,3601,11,0) = some P783L3601S11O0.box := by decide +kernel
theorem sourceP783L3601S12O0 : source (783,3601,12,0) = some P783L3601S12O0.box := by decide +kernel
theorem sourceP783L3601S13O0 : source (783,3601,13,0) = some P783L3601S13O0.box := by decide +kernel
theorem sourceP783L3605S1O0 : source (783,3605,1,0) = some P783L3605S1O0.box := by decide +kernel
theorem sourceP783L3625S0O0 : source (783,3625,0,0) = some P783L3625S0O0.box := by decide +kernel
theorem sourceP783L3625S1O0 : source (783,3625,1,0) = some P783L3625S1O0.box := by decide +kernel
theorem sourceP783L3625S2O0 : source (783,3625,2,0) = some P783L3625S2O0.box := by decide +kernel
theorem sourceP783L3686S0O0 : source (783,3686,0,0) = some P783L3686S0O0.box := by decide +kernel
theorem sourceP783L3686S1O0 : source (783,3686,1,0) = some P783L3686S1O0.box := by decide +kernel
theorem sourceP783L3686S2O0 : source (783,3686,2,0) = some P783L3686S2O0.box := by decide +kernel
theorem sourceP783L3686S4O0 : source (783,3686,4,0) = some P783L3686S4O0.box := by decide +kernel
theorem sourceP783L3686S6O0 : source (783,3686,6,0) = some P783L3686S6O0.box := by decide +kernel
theorem sourceP783L3701S0O0 : source (783,3701,0,0) = some P783L3701S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,3601,4,0) ∨ k = (783,3601,6,0) ∨ k = (783,3601,9,0) ∨ k = (783,3601,11,0) ∨ k = (783,3601,12,0) ∨ k = (783,3601,13,0) ∨ k = (783,3605,1,0) ∨ k = (783,3625,0,0) ∨ k = (783,3625,1,0) ∨ k = (783,3625,2,0) ∨ k = (783,3686,0,0) ∨ k = (783,3686,1,0) ∨ k = (783,3686,2,0) ∨ k = (783,3686,4,0) ∨ k = (783,3686,6,0) ∨ k = (783,3701,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L3601S4O0.box = b := Option.some.inj (sourceP783L3601S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0031.rowP783L3601S4O0 p w inside
  · subst k
    have same : P783L3601S6O0.box = b := Option.some.inj (sourceP783L3601S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0031.rowP783L3601S6O0 p w inside
  · subst k
    have same : P783L3601S9O0.box = b := Option.some.inj (sourceP783L3601S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0031.rowP783L3601S9O0 p w inside
  · subst k
    have same : P783L3601S11O0.box = b := Option.some.inj (sourceP783L3601S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0031.rowP783L3601S11O0 p w inside
  · subst k
    have same : P783L3601S12O0.box = b := Option.some.inj (sourceP783L3601S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0031.rowP783L3601S12O0 p w inside
  · subst k
    have same : P783L3601S13O0.box = b := Option.some.inj (sourceP783L3601S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0031.rowP783L3601S13O0 p w inside
  · subst k
    have same : P783L3605S1O0.box = b := Option.some.inj (sourceP783L3605S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0031.rowP783L3605S1O0 p w inside
  · subst k
    have same : P783L3625S0O0.box = b := Option.some.inj (sourceP783L3625S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0031.rowP783L3625S0O0 p w inside
  · subst k
    have same : P783L3625S1O0.box = b := Option.some.inj (sourceP783L3625S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0031.rowP783L3625S1O0 p w inside
  · subst k
    have same : P783L3625S2O0.box = b := Option.some.inj (sourceP783L3625S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0031.rowP783L3625S2O0 p w inside
  · subst k
    have same : P783L3686S0O0.box = b := Option.some.inj (sourceP783L3686S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0031.rowP783L3686S0O0 p w inside
  · subst k
    have same : P783L3686S1O0.box = b := Option.some.inj (sourceP783L3686S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0031.rowP783L3686S1O0 p w inside
  · subst k
    have same : P783L3686S2O0.box = b := Option.some.inj (sourceP783L3686S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0031.rowP783L3686S2O0 p w inside
  · subst k
    have same : P783L3686S4O0.box = b := Option.some.inj (sourceP783L3686S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0031.rowP783L3686S4O0 p w inside
  · subst k
    have same : P783L3686S6O0.box = b := Option.some.inj (sourceP783L3686S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0031.rowP783L3686S6O0 p w inside
  · subst k
    have same : P783L3701S0O0.box = b := Option.some.inj (sourceP783L3701S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0031.rowP783L3701S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0031
