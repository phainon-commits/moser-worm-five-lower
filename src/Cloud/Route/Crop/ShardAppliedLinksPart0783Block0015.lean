import Cloud.Route.Crop.AppliedLinksPart0783Block0015
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0015
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,1810,21,0),P783L1810S21O0.box),((783,1811,4,0),P783L1811S4O0.box),((783,1812,1,0),P783L1812S1O0.box),((783,1812,3,0),P783L1812S3O0.box),((783,1812,4,0),P783L1812S4O0.box),((783,1812,6,0),P783L1812S6O0.box),((783,1812,7,0),P783L1812S7O0.box),((783,1816,0,0),P783L1816S0O0.box),((783,1816,1,0),P783L1816S1O0.box),((783,1816,2,0),P783L1816S2O0.box),((783,1816,4,0),P783L1816S4O0.box),((783,1816,6,0),P783L1816S6O0.box),((783,1816,7,0),P783L1816S7O0.box),((783,1816,9,0),P783L1816S9O0.box),((783,1816,10,0),P783L1816S10O0.box),((783,1816,11,0),P783L1816S11O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L1810S21O0 : source (783,1810,21,0) = some P783L1810S21O0.box := by decide +kernel
theorem sourceP783L1811S4O0 : source (783,1811,4,0) = some P783L1811S4O0.box := by decide +kernel
theorem sourceP783L1812S1O0 : source (783,1812,1,0) = some P783L1812S1O0.box := by decide +kernel
theorem sourceP783L1812S3O0 : source (783,1812,3,0) = some P783L1812S3O0.box := by decide +kernel
theorem sourceP783L1812S4O0 : source (783,1812,4,0) = some P783L1812S4O0.box := by decide +kernel
theorem sourceP783L1812S6O0 : source (783,1812,6,0) = some P783L1812S6O0.box := by decide +kernel
theorem sourceP783L1812S7O0 : source (783,1812,7,0) = some P783L1812S7O0.box := by decide +kernel
theorem sourceP783L1816S0O0 : source (783,1816,0,0) = some P783L1816S0O0.box := by decide +kernel
theorem sourceP783L1816S1O0 : source (783,1816,1,0) = some P783L1816S1O0.box := by decide +kernel
theorem sourceP783L1816S2O0 : source (783,1816,2,0) = some P783L1816S2O0.box := by decide +kernel
theorem sourceP783L1816S4O0 : source (783,1816,4,0) = some P783L1816S4O0.box := by decide +kernel
theorem sourceP783L1816S6O0 : source (783,1816,6,0) = some P783L1816S6O0.box := by decide +kernel
theorem sourceP783L1816S7O0 : source (783,1816,7,0) = some P783L1816S7O0.box := by decide +kernel
theorem sourceP783L1816S9O0 : source (783,1816,9,0) = some P783L1816S9O0.box := by decide +kernel
theorem sourceP783L1816S10O0 : source (783,1816,10,0) = some P783L1816S10O0.box := by decide +kernel
theorem sourceP783L1816S11O0 : source (783,1816,11,0) = some P783L1816S11O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,1810,21,0) ∨ k = (783,1811,4,0) ∨ k = (783,1812,1,0) ∨ k = (783,1812,3,0) ∨ k = (783,1812,4,0) ∨ k = (783,1812,6,0) ∨ k = (783,1812,7,0) ∨ k = (783,1816,0,0) ∨ k = (783,1816,1,0) ∨ k = (783,1816,2,0) ∨ k = (783,1816,4,0) ∨ k = (783,1816,6,0) ∨ k = (783,1816,7,0) ∨ k = (783,1816,9,0) ∨ k = (783,1816,10,0) ∨ k = (783,1816,11,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L1810S21O0.box = b := Option.some.inj (sourceP783L1810S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0015.rowP783L1810S21O0 p w inside
  · subst k
    have same : P783L1811S4O0.box = b := Option.some.inj (sourceP783L1811S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0015.rowP783L1811S4O0 p w inside
  · subst k
    have same : P783L1812S1O0.box = b := Option.some.inj (sourceP783L1812S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0015.rowP783L1812S1O0 p w inside
  · subst k
    have same : P783L1812S3O0.box = b := Option.some.inj (sourceP783L1812S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0015.rowP783L1812S3O0 p w inside
  · subst k
    have same : P783L1812S4O0.box = b := Option.some.inj (sourceP783L1812S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0015.rowP783L1812S4O0 p w inside
  · subst k
    have same : P783L1812S6O0.box = b := Option.some.inj (sourceP783L1812S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0015.rowP783L1812S6O0 p w inside
  · subst k
    have same : P783L1812S7O0.box = b := Option.some.inj (sourceP783L1812S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0015.rowP783L1812S7O0 p w inside
  · subst k
    have same : P783L1816S0O0.box = b := Option.some.inj (sourceP783L1816S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0015.rowP783L1816S0O0 p w inside
  · subst k
    have same : P783L1816S1O0.box = b := Option.some.inj (sourceP783L1816S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0015.rowP783L1816S1O0 p w inside
  · subst k
    have same : P783L1816S2O0.box = b := Option.some.inj (sourceP783L1816S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0015.rowP783L1816S2O0 p w inside
  · subst k
    have same : P783L1816S4O0.box = b := Option.some.inj (sourceP783L1816S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0015.rowP783L1816S4O0 p w inside
  · subst k
    have same : P783L1816S6O0.box = b := Option.some.inj (sourceP783L1816S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0015.rowP783L1816S6O0 p w inside
  · subst k
    have same : P783L1816S7O0.box = b := Option.some.inj (sourceP783L1816S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0015.rowP783L1816S7O0 p w inside
  · subst k
    have same : P783L1816S9O0.box = b := Option.some.inj (sourceP783L1816S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0015.rowP783L1816S9O0 p w inside
  · subst k
    have same : P783L1816S10O0.box = b := Option.some.inj (sourceP783L1816S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0015.rowP783L1816S10O0 p w inside
  · subst k
    have same : P783L1816S11O0.box = b := Option.some.inj (sourceP783L1816S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0015.rowP783L1816S11O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0015
