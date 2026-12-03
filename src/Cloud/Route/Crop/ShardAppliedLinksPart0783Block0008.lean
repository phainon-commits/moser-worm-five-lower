import Cloud.Route.Crop.AppliedLinksPart0783Block0008
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,1510,4,0),P783L1510S4O0.box),((783,1510,5,0),P783L1510S5O0.box),((783,1510,6,0),P783L1510S6O0.box),((783,1510,7,0),P783L1510S7O0.box),((783,1510,8,0),P783L1510S8O0.box),((783,1513,1,0),P783L1513S1O0.box),((783,1513,2,0),P783L1513S2O0.box),((783,1527,0,0),P783L1527S0O0.box),((783,1527,1,0),P783L1527S1O0.box),((783,1527,2,0),P783L1527S2O0.box),((783,1527,3,0),P783L1527S3O0.box),((783,1527,4,0),P783L1527S4O0.box),((783,1529,0,0),P783L1529S0O0.box),((783,1529,1,0),P783L1529S1O0.box),((783,1529,2,0),P783L1529S2O0.box),((783,1529,3,0),P783L1529S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L1510S4O0 : source (783,1510,4,0) = some P783L1510S4O0.box := by decide +kernel
theorem sourceP783L1510S5O0 : source (783,1510,5,0) = some P783L1510S5O0.box := by decide +kernel
theorem sourceP783L1510S6O0 : source (783,1510,6,0) = some P783L1510S6O0.box := by decide +kernel
theorem sourceP783L1510S7O0 : source (783,1510,7,0) = some P783L1510S7O0.box := by decide +kernel
theorem sourceP783L1510S8O0 : source (783,1510,8,0) = some P783L1510S8O0.box := by decide +kernel
theorem sourceP783L1513S1O0 : source (783,1513,1,0) = some P783L1513S1O0.box := by decide +kernel
theorem sourceP783L1513S2O0 : source (783,1513,2,0) = some P783L1513S2O0.box := by decide +kernel
theorem sourceP783L1527S0O0 : source (783,1527,0,0) = some P783L1527S0O0.box := by decide +kernel
theorem sourceP783L1527S1O0 : source (783,1527,1,0) = some P783L1527S1O0.box := by decide +kernel
theorem sourceP783L1527S2O0 : source (783,1527,2,0) = some P783L1527S2O0.box := by decide +kernel
theorem sourceP783L1527S3O0 : source (783,1527,3,0) = some P783L1527S3O0.box := by decide +kernel
theorem sourceP783L1527S4O0 : source (783,1527,4,0) = some P783L1527S4O0.box := by decide +kernel
theorem sourceP783L1529S0O0 : source (783,1529,0,0) = some P783L1529S0O0.box := by decide +kernel
theorem sourceP783L1529S1O0 : source (783,1529,1,0) = some P783L1529S1O0.box := by decide +kernel
theorem sourceP783L1529S2O0 : source (783,1529,2,0) = some P783L1529S2O0.box := by decide +kernel
theorem sourceP783L1529S3O0 : source (783,1529,3,0) = some P783L1529S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,1510,4,0) ∨ k = (783,1510,5,0) ∨ k = (783,1510,6,0) ∨ k = (783,1510,7,0) ∨ k = (783,1510,8,0) ∨ k = (783,1513,1,0) ∨ k = (783,1513,2,0) ∨ k = (783,1527,0,0) ∨ k = (783,1527,1,0) ∨ k = (783,1527,2,0) ∨ k = (783,1527,3,0) ∨ k = (783,1527,4,0) ∨ k = (783,1529,0,0) ∨ k = (783,1529,1,0) ∨ k = (783,1529,2,0) ∨ k = (783,1529,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L1510S4O0.box = b := Option.some.inj (sourceP783L1510S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0008.rowP783L1510S4O0 p w inside
  · subst k
    have same : P783L1510S5O0.box = b := Option.some.inj (sourceP783L1510S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0008.rowP783L1510S5O0 p w inside
  · subst k
    have same : P783L1510S6O0.box = b := Option.some.inj (sourceP783L1510S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0008.rowP783L1510S6O0 p w inside
  · subst k
    have same : P783L1510S7O0.box = b := Option.some.inj (sourceP783L1510S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0008.rowP783L1510S7O0 p w inside
  · subst k
    have same : P783L1510S8O0.box = b := Option.some.inj (sourceP783L1510S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0008.rowP783L1510S8O0 p w inside
  · subst k
    have same : P783L1513S1O0.box = b := Option.some.inj (sourceP783L1513S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0008.rowP783L1513S1O0 p w inside
  · subst k
    have same : P783L1513S2O0.box = b := Option.some.inj (sourceP783L1513S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0008.rowP783L1513S2O0 p w inside
  · subst k
    have same : P783L1527S0O0.box = b := Option.some.inj (sourceP783L1527S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0008.rowP783L1527S0O0 p w inside
  · subst k
    have same : P783L1527S1O0.box = b := Option.some.inj (sourceP783L1527S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0008.rowP783L1527S1O0 p w inside
  · subst k
    have same : P783L1527S2O0.box = b := Option.some.inj (sourceP783L1527S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0008.rowP783L1527S2O0 p w inside
  · subst k
    have same : P783L1527S3O0.box = b := Option.some.inj (sourceP783L1527S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0008.rowP783L1527S3O0 p w inside
  · subst k
    have same : P783L1527S4O0.box = b := Option.some.inj (sourceP783L1527S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0008.rowP783L1527S4O0 p w inside
  · subst k
    have same : P783L1529S0O0.box = b := Option.some.inj (sourceP783L1529S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0008.rowP783L1529S0O0 p w inside
  · subst k
    have same : P783L1529S1O0.box = b := Option.some.inj (sourceP783L1529S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0008.rowP783L1529S1O0 p w inside
  · subst k
    have same : P783L1529S2O0.box = b := Option.some.inj (sourceP783L1529S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0008.rowP783L1529S2O0 p w inside
  · subst k
    have same : P783L1529S3O0.box = b := Option.some.inj (sourceP783L1529S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0008.rowP783L1529S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0008
