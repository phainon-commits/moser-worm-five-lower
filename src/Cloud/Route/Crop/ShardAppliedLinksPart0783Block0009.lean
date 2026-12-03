import Cloud.Route.Crop.AppliedLinksPart0783Block0009
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,1529,4,0),P783L1529S4O0.box),((783,1529,5,0),P783L1529S5O0.box),((783,1529,6,0),P783L1529S6O0.box),((783,1529,7,0),P783L1529S7O0.box),((783,1529,8,0),P783L1529S8O0.box),((783,1533,0,0),P783L1533S0O0.box),((783,1533,2,0),P783L1533S2O0.box),((783,1533,3,0),P783L1533S3O0.box),((783,1533,5,0),P783L1533S5O0.box),((783,1533,6,0),P783L1533S6O0.box),((783,1533,9,0),P783L1533S9O0.box),((783,1533,10,0),P783L1533S10O0.box),((783,1533,15,0),P783L1533S15O0.box),((783,1555,0,0),P783L1555S0O0.box),((783,1555,5,0),P783L1555S5O0.box),((783,1601,0,0),P783L1601S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L1529S4O0 : source (783,1529,4,0) = some P783L1529S4O0.box := by decide +kernel
theorem sourceP783L1529S5O0 : source (783,1529,5,0) = some P783L1529S5O0.box := by decide +kernel
theorem sourceP783L1529S6O0 : source (783,1529,6,0) = some P783L1529S6O0.box := by decide +kernel
theorem sourceP783L1529S7O0 : source (783,1529,7,0) = some P783L1529S7O0.box := by decide +kernel
theorem sourceP783L1529S8O0 : source (783,1529,8,0) = some P783L1529S8O0.box := by decide +kernel
theorem sourceP783L1533S0O0 : source (783,1533,0,0) = some P783L1533S0O0.box := by decide +kernel
theorem sourceP783L1533S2O0 : source (783,1533,2,0) = some P783L1533S2O0.box := by decide +kernel
theorem sourceP783L1533S3O0 : source (783,1533,3,0) = some P783L1533S3O0.box := by decide +kernel
theorem sourceP783L1533S5O0 : source (783,1533,5,0) = some P783L1533S5O0.box := by decide +kernel
theorem sourceP783L1533S6O0 : source (783,1533,6,0) = some P783L1533S6O0.box := by decide +kernel
theorem sourceP783L1533S9O0 : source (783,1533,9,0) = some P783L1533S9O0.box := by decide +kernel
theorem sourceP783L1533S10O0 : source (783,1533,10,0) = some P783L1533S10O0.box := by decide +kernel
theorem sourceP783L1533S15O0 : source (783,1533,15,0) = some P783L1533S15O0.box := by decide +kernel
theorem sourceP783L1555S0O0 : source (783,1555,0,0) = some P783L1555S0O0.box := by decide +kernel
theorem sourceP783L1555S5O0 : source (783,1555,5,0) = some P783L1555S5O0.box := by decide +kernel
theorem sourceP783L1601S0O0 : source (783,1601,0,0) = some P783L1601S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,1529,4,0) ∨ k = (783,1529,5,0) ∨ k = (783,1529,6,0) ∨ k = (783,1529,7,0) ∨ k = (783,1529,8,0) ∨ k = (783,1533,0,0) ∨ k = (783,1533,2,0) ∨ k = (783,1533,3,0) ∨ k = (783,1533,5,0) ∨ k = (783,1533,6,0) ∨ k = (783,1533,9,0) ∨ k = (783,1533,10,0) ∨ k = (783,1533,15,0) ∨ k = (783,1555,0,0) ∨ k = (783,1555,5,0) ∨ k = (783,1601,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L1529S4O0.box = b := Option.some.inj (sourceP783L1529S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0009.rowP783L1529S4O0 p w inside
  · subst k
    have same : P783L1529S5O0.box = b := Option.some.inj (sourceP783L1529S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0009.rowP783L1529S5O0 p w inside
  · subst k
    have same : P783L1529S6O0.box = b := Option.some.inj (sourceP783L1529S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0009.rowP783L1529S6O0 p w inside
  · subst k
    have same : P783L1529S7O0.box = b := Option.some.inj (sourceP783L1529S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0009.rowP783L1529S7O0 p w inside
  · subst k
    have same : P783L1529S8O0.box = b := Option.some.inj (sourceP783L1529S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0009.rowP783L1529S8O0 p w inside
  · subst k
    have same : P783L1533S0O0.box = b := Option.some.inj (sourceP783L1533S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0009.rowP783L1533S0O0 p w inside
  · subst k
    have same : P783L1533S2O0.box = b := Option.some.inj (sourceP783L1533S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0009.rowP783L1533S2O0 p w inside
  · subst k
    have same : P783L1533S3O0.box = b := Option.some.inj (sourceP783L1533S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0009.rowP783L1533S3O0 p w inside
  · subst k
    have same : P783L1533S5O0.box = b := Option.some.inj (sourceP783L1533S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0009.rowP783L1533S5O0 p w inside
  · subst k
    have same : P783L1533S6O0.box = b := Option.some.inj (sourceP783L1533S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0009.rowP783L1533S6O0 p w inside
  · subst k
    have same : P783L1533S9O0.box = b := Option.some.inj (sourceP783L1533S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0009.rowP783L1533S9O0 p w inside
  · subst k
    have same : P783L1533S10O0.box = b := Option.some.inj (sourceP783L1533S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0009.rowP783L1533S10O0 p w inside
  · subst k
    have same : P783L1533S15O0.box = b := Option.some.inj (sourceP783L1533S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0009.rowP783L1533S15O0 p w inside
  · subst k
    have same : P783L1555S0O0.box = b := Option.some.inj (sourceP783L1555S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0009.rowP783L1555S0O0 p w inside
  · subst k
    have same : P783L1555S5O0.box = b := Option.some.inj (sourceP783L1555S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0009.rowP783L1555S5O0 p w inside
  · subst k
    have same : P783L1601S0O0.box = b := Option.some.inj (sourceP783L1601S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0009.rowP783L1601S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0009
