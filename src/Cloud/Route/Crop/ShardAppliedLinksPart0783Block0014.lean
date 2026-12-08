import Cloud.Route.Crop.AppliedLinksPart0783Block0014
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,1780,1,0),P783L1780S1O0.box),((783,1781,0,0),P783L1781S0O0.box),((783,1781,1,0),P783L1781S1O0.box),((783,1782,1,0),P783L1782S1O0.box),((783,1805,0,0),P783L1805S0O0.box),((783,1805,1,0),P783L1805S1O0.box),((783,1805,2,0),P783L1805S2O0.box),((783,1809,1,0),P783L1809S1O0.box),((783,1809,6,0),P783L1809S6O0.box),((783,1809,12,0),P783L1809S12O0.box),((783,1810,1,0),P783L1810S1O0.box),((783,1810,5,0),P783L1810S5O0.box),((783,1810,7,0),P783L1810S7O0.box),((783,1810,12,0),P783L1810S12O0.box),((783,1810,13,0),P783L1810S13O0.box),((783,1810,19,0),P783L1810S19O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L1780S1O0 : source (783,1780,1,0) = some P783L1780S1O0.box := by decide +kernel
theorem sourceP783L1781S0O0 : source (783,1781,0,0) = some P783L1781S0O0.box := by decide +kernel
theorem sourceP783L1781S1O0 : source (783,1781,1,0) = some P783L1781S1O0.box := by decide +kernel
theorem sourceP783L1782S1O0 : source (783,1782,1,0) = some P783L1782S1O0.box := by decide +kernel
theorem sourceP783L1805S0O0 : source (783,1805,0,0) = some P783L1805S0O0.box := by decide +kernel
theorem sourceP783L1805S1O0 : source (783,1805,1,0) = some P783L1805S1O0.box := by decide +kernel
theorem sourceP783L1805S2O0 : source (783,1805,2,0) = some P783L1805S2O0.box := by decide +kernel
theorem sourceP783L1809S1O0 : source (783,1809,1,0) = some P783L1809S1O0.box := by decide +kernel
theorem sourceP783L1809S6O0 : source (783,1809,6,0) = some P783L1809S6O0.box := by decide +kernel
theorem sourceP783L1809S12O0 : source (783,1809,12,0) = some P783L1809S12O0.box := by decide +kernel
theorem sourceP783L1810S1O0 : source (783,1810,1,0) = some P783L1810S1O0.box := by decide +kernel
theorem sourceP783L1810S5O0 : source (783,1810,5,0) = some P783L1810S5O0.box := by decide +kernel
theorem sourceP783L1810S7O0 : source (783,1810,7,0) = some P783L1810S7O0.box := by decide +kernel
theorem sourceP783L1810S12O0 : source (783,1810,12,0) = some P783L1810S12O0.box := by decide +kernel
theorem sourceP783L1810S13O0 : source (783,1810,13,0) = some P783L1810S13O0.box := by decide +kernel
theorem sourceP783L1810S19O0 : source (783,1810,19,0) = some P783L1810S19O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,1780,1,0) ∨ k = (783,1781,0,0) ∨ k = (783,1781,1,0) ∨ k = (783,1782,1,0) ∨ k = (783,1805,0,0) ∨ k = (783,1805,1,0) ∨ k = (783,1805,2,0) ∨ k = (783,1809,1,0) ∨ k = (783,1809,6,0) ∨ k = (783,1809,12,0) ∨ k = (783,1810,1,0) ∨ k = (783,1810,5,0) ∨ k = (783,1810,7,0) ∨ k = (783,1810,12,0) ∨ k = (783,1810,13,0) ∨ k = (783,1810,19,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L1780S1O0.box = b := Option.some.inj (sourceP783L1780S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0014.rowP783L1780S1O0 p w inside
  · subst k
    have same : P783L1781S0O0.box = b := Option.some.inj (sourceP783L1781S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0014.rowP783L1781S0O0 p w inside
  · subst k
    have same : P783L1781S1O0.box = b := Option.some.inj (sourceP783L1781S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0014.rowP783L1781S1O0 p w inside
  · subst k
    have same : P783L1782S1O0.box = b := Option.some.inj (sourceP783L1782S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0014.rowP783L1782S1O0 p w inside
  · subst k
    have same : P783L1805S0O0.box = b := Option.some.inj (sourceP783L1805S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0014.rowP783L1805S0O0 p w inside
  · subst k
    have same : P783L1805S1O0.box = b := Option.some.inj (sourceP783L1805S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0014.rowP783L1805S1O0 p w inside
  · subst k
    have same : P783L1805S2O0.box = b := Option.some.inj (sourceP783L1805S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0014.rowP783L1805S2O0 p w inside
  · subst k
    have same : P783L1809S1O0.box = b := Option.some.inj (sourceP783L1809S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0014.rowP783L1809S1O0 p w inside
  · subst k
    have same : P783L1809S6O0.box = b := Option.some.inj (sourceP783L1809S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0014.rowP783L1809S6O0 p w inside
  · subst k
    have same : P783L1809S12O0.box = b := Option.some.inj (sourceP783L1809S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0014.rowP783L1809S12O0 p w inside
  · subst k
    have same : P783L1810S1O0.box = b := Option.some.inj (sourceP783L1810S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0014.rowP783L1810S1O0 p w inside
  · subst k
    have same : P783L1810S5O0.box = b := Option.some.inj (sourceP783L1810S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0014.rowP783L1810S5O0 p w inside
  · subst k
    have same : P783L1810S7O0.box = b := Option.some.inj (sourceP783L1810S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0014.rowP783L1810S7O0 p w inside
  · subst k
    have same : P783L1810S12O0.box = b := Option.some.inj (sourceP783L1810S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0014.rowP783L1810S12O0 p w inside
  · subst k
    have same : P783L1810S13O0.box = b := Option.some.inj (sourceP783L1810S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0014.rowP783L1810S13O0 p w inside
  · subst k
    have same : P783L1810S19O0.box = b := Option.some.inj (sourceP783L1810S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0014.rowP783L1810S19O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0014
