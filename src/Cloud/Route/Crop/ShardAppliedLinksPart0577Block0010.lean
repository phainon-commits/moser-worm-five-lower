import Cloud.Route.Crop.AppliedLinksPart0577Block0010
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((577,807,2,0),P577L807S2O0.box),((577,809,1,0),P577L809S1O0.box),((577,810,1,0),P577L810S1O0.box),((577,815,0,0),P577L815S0O0.box),((577,820,0,0),P577L820S0O0.box),((577,828,1,0),P577L828S1O0.box),((577,828,2,0),P577L828S2O0.box),((577,828,3,0),P577L828S3O0.box),((577,828,4,0),P577L828S4O0.box),((577,828,5,0),P577L828S5O0.box),((577,828,6,0),P577L828S6O0.box),((577,828,7,0),P577L828S7O0.box),((577,828,8,0),P577L828S8O0.box),((577,839,0,0),P577L839S0O0.box),((577,839,1,0),P577L839S1O0.box),((577,839,3,0),P577L839S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP577L807S2O0 : source (577,807,2,0) = some P577L807S2O0.box := by decide +kernel
theorem sourceP577L809S1O0 : source (577,809,1,0) = some P577L809S1O0.box := by decide +kernel
theorem sourceP577L810S1O0 : source (577,810,1,0) = some P577L810S1O0.box := by decide +kernel
theorem sourceP577L815S0O0 : source (577,815,0,0) = some P577L815S0O0.box := by decide +kernel
theorem sourceP577L820S0O0 : source (577,820,0,0) = some P577L820S0O0.box := by decide +kernel
theorem sourceP577L828S1O0 : source (577,828,1,0) = some P577L828S1O0.box := by decide +kernel
theorem sourceP577L828S2O0 : source (577,828,2,0) = some P577L828S2O0.box := by decide +kernel
theorem sourceP577L828S3O0 : source (577,828,3,0) = some P577L828S3O0.box := by decide +kernel
theorem sourceP577L828S4O0 : source (577,828,4,0) = some P577L828S4O0.box := by decide +kernel
theorem sourceP577L828S5O0 : source (577,828,5,0) = some P577L828S5O0.box := by decide +kernel
theorem sourceP577L828S6O0 : source (577,828,6,0) = some P577L828S6O0.box := by decide +kernel
theorem sourceP577L828S7O0 : source (577,828,7,0) = some P577L828S7O0.box := by decide +kernel
theorem sourceP577L828S8O0 : source (577,828,8,0) = some P577L828S8O0.box := by decide +kernel
theorem sourceP577L839S0O0 : source (577,839,0,0) = some P577L839S0O0.box := by decide +kernel
theorem sourceP577L839S1O0 : source (577,839,1,0) = some P577L839S1O0.box := by decide +kernel
theorem sourceP577L839S3O0 : source (577,839,3,0) = some P577L839S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (577,807,2,0) ∨ k = (577,809,1,0) ∨ k = (577,810,1,0) ∨ k = (577,815,0,0) ∨ k = (577,820,0,0) ∨ k = (577,828,1,0) ∨ k = (577,828,2,0) ∨ k = (577,828,3,0) ∨ k = (577,828,4,0) ∨ k = (577,828,5,0) ∨ k = (577,828,6,0) ∨ k = (577,828,7,0) ∨ k = (577,828,8,0) ∨ k = (577,839,0,0) ∨ k = (577,839,1,0) ∨ k = (577,839,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0577.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P577L807S2O0.box = b := Option.some.inj (sourceP577L807S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0010.rowP577L807S2O0 p w inside
  · subst k
    have same : P577L809S1O0.box = b := Option.some.inj (sourceP577L809S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0010.rowP577L809S1O0 p w inside
  · subst k
    have same : P577L810S1O0.box = b := Option.some.inj (sourceP577L810S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0010.rowP577L810S1O0 p w inside
  · subst k
    have same : P577L815S0O0.box = b := Option.some.inj (sourceP577L815S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0010.rowP577L815S0O0 p w inside
  · subst k
    have same : P577L820S0O0.box = b := Option.some.inj (sourceP577L820S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0010.rowP577L820S0O0 p w inside
  · subst k
    have same : P577L828S1O0.box = b := Option.some.inj (sourceP577L828S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0010.rowP577L828S1O0 p w inside
  · subst k
    have same : P577L828S2O0.box = b := Option.some.inj (sourceP577L828S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0010.rowP577L828S2O0 p w inside
  · subst k
    have same : P577L828S3O0.box = b := Option.some.inj (sourceP577L828S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0010.rowP577L828S3O0 p w inside
  · subst k
    have same : P577L828S4O0.box = b := Option.some.inj (sourceP577L828S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0010.rowP577L828S4O0 p w inside
  · subst k
    have same : P577L828S5O0.box = b := Option.some.inj (sourceP577L828S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0010.rowP577L828S5O0 p w inside
  · subst k
    have same : P577L828S6O0.box = b := Option.some.inj (sourceP577L828S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0010.rowP577L828S6O0 p w inside
  · subst k
    have same : P577L828S7O0.box = b := Option.some.inj (sourceP577L828S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0010.rowP577L828S7O0 p w inside
  · subst k
    have same : P577L828S8O0.box = b := Option.some.inj (sourceP577L828S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0010.rowP577L828S8O0 p w inside
  · subst k
    have same : P577L839S0O0.box = b := Option.some.inj (sourceP577L839S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0010.rowP577L839S0O0 p w inside
  · subst k
    have same : P577L839S1O0.box = b := Option.some.inj (sourceP577L839S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0010.rowP577L839S1O0 p w inside
  · subst k
    have same : P577L839S3O0.box = b := Option.some.inj (sourceP577L839S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0010.rowP577L839S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0010
