import Cloud.Route.Crop.AppliedLinksPart0783Block0024
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0024
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,2053,6,0),P783L2053S6O0.box),((783,2053,7,0),P783L2053S7O0.box),((783,2053,8,0),P783L2053S8O0.box),((783,2053,9,0),P783L2053S9O0.box),((783,2053,10,0),P783L2053S10O0.box),((783,2053,11,0),P783L2053S11O0.box),((783,2053,12,0),P783L2053S12O0.box),((783,2053,13,0),P783L2053S13O0.box),((783,2053,14,0),P783L2053S14O0.box),((783,2053,15,0),P783L2053S15O0.box),((783,2055,0,0),P783L2055S0O0.box),((783,2055,2,0),P783L2055S2O0.box),((783,2059,0,0),P783L2059S0O0.box),((783,2059,1,0),P783L2059S1O0.box),((783,2083,0,0),P783L2083S0O0.box),((783,2083,1,0),P783L2083S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L2053S6O0 : source (783,2053,6,0) = some P783L2053S6O0.box := by decide +kernel
theorem sourceP783L2053S7O0 : source (783,2053,7,0) = some P783L2053S7O0.box := by decide +kernel
theorem sourceP783L2053S8O0 : source (783,2053,8,0) = some P783L2053S8O0.box := by decide +kernel
theorem sourceP783L2053S9O0 : source (783,2053,9,0) = some P783L2053S9O0.box := by decide +kernel
theorem sourceP783L2053S10O0 : source (783,2053,10,0) = some P783L2053S10O0.box := by decide +kernel
theorem sourceP783L2053S11O0 : source (783,2053,11,0) = some P783L2053S11O0.box := by decide +kernel
theorem sourceP783L2053S12O0 : source (783,2053,12,0) = some P783L2053S12O0.box := by decide +kernel
theorem sourceP783L2053S13O0 : source (783,2053,13,0) = some P783L2053S13O0.box := by decide +kernel
theorem sourceP783L2053S14O0 : source (783,2053,14,0) = some P783L2053S14O0.box := by decide +kernel
theorem sourceP783L2053S15O0 : source (783,2053,15,0) = some P783L2053S15O0.box := by decide +kernel
theorem sourceP783L2055S0O0 : source (783,2055,0,0) = some P783L2055S0O0.box := by decide +kernel
theorem sourceP783L2055S2O0 : source (783,2055,2,0) = some P783L2055S2O0.box := by decide +kernel
theorem sourceP783L2059S0O0 : source (783,2059,0,0) = some P783L2059S0O0.box := by decide +kernel
theorem sourceP783L2059S1O0 : source (783,2059,1,0) = some P783L2059S1O0.box := by decide +kernel
theorem sourceP783L2083S0O0 : source (783,2083,0,0) = some P783L2083S0O0.box := by decide +kernel
theorem sourceP783L2083S1O0 : source (783,2083,1,0) = some P783L2083S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,2053,6,0) ∨ k = (783,2053,7,0) ∨ k = (783,2053,8,0) ∨ k = (783,2053,9,0) ∨ k = (783,2053,10,0) ∨ k = (783,2053,11,0) ∨ k = (783,2053,12,0) ∨ k = (783,2053,13,0) ∨ k = (783,2053,14,0) ∨ k = (783,2053,15,0) ∨ k = (783,2055,0,0) ∨ k = (783,2055,2,0) ∨ k = (783,2059,0,0) ∨ k = (783,2059,1,0) ∨ k = (783,2083,0,0) ∨ k = (783,2083,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L2053S6O0.box = b := Option.some.inj (sourceP783L2053S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0024.rowP783L2053S6O0 p w inside
  · subst k
    have same : P783L2053S7O0.box = b := Option.some.inj (sourceP783L2053S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0024.rowP783L2053S7O0 p w inside
  · subst k
    have same : P783L2053S8O0.box = b := Option.some.inj (sourceP783L2053S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0024.rowP783L2053S8O0 p w inside
  · subst k
    have same : P783L2053S9O0.box = b := Option.some.inj (sourceP783L2053S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0024.rowP783L2053S9O0 p w inside
  · subst k
    have same : P783L2053S10O0.box = b := Option.some.inj (sourceP783L2053S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0024.rowP783L2053S10O0 p w inside
  · subst k
    have same : P783L2053S11O0.box = b := Option.some.inj (sourceP783L2053S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0024.rowP783L2053S11O0 p w inside
  · subst k
    have same : P783L2053S12O0.box = b := Option.some.inj (sourceP783L2053S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0024.rowP783L2053S12O0 p w inside
  · subst k
    have same : P783L2053S13O0.box = b := Option.some.inj (sourceP783L2053S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0024.rowP783L2053S13O0 p w inside
  · subst k
    have same : P783L2053S14O0.box = b := Option.some.inj (sourceP783L2053S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0024.rowP783L2053S14O0 p w inside
  · subst k
    have same : P783L2053S15O0.box = b := Option.some.inj (sourceP783L2053S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0024.rowP783L2053S15O0 p w inside
  · subst k
    have same : P783L2055S0O0.box = b := Option.some.inj (sourceP783L2055S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0024.rowP783L2055S0O0 p w inside
  · subst k
    have same : P783L2055S2O0.box = b := Option.some.inj (sourceP783L2055S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0024.rowP783L2055S2O0 p w inside
  · subst k
    have same : P783L2059S0O0.box = b := Option.some.inj (sourceP783L2059S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0024.rowP783L2059S0O0 p w inside
  · subst k
    have same : P783L2059S1O0.box = b := Option.some.inj (sourceP783L2059S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0024.rowP783L2059S1O0 p w inside
  · subst k
    have same : P783L2083S0O0.box = b := Option.some.inj (sourceP783L2083S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0024.rowP783L2083S0O0 p w inside
  · subst k
    have same : P783L2083S1O0.box = b := Option.some.inj (sourceP783L2083S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0024.rowP783L2083S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0024
