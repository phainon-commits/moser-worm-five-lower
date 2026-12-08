import Cloud.Route.Crop.AppliedLinksPart0577Block0011
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((577,839,6,0),P577L839S6O0.box),((577,839,8,0),P577L839S8O0.box),((577,839,10,0),P577L839S10O0.box),((577,841,0,0),P577L841S0O0.box),((577,841,1,0),P577L841S1O0.box),((577,841,2,0),P577L841S2O0.box),((577,841,3,0),P577L841S3O0.box),((577,841,4,0),P577L841S4O0.box),((577,841,5,0),P577L841S5O0.box),((577,841,6,0),P577L841S6O0.box),((577,841,7,0),P577L841S7O0.box),((577,843,0,0),P577L843S0O0.box),((577,844,0,0),P577L844S0O0.box),((577,844,1,0),P577L844S1O0.box),((577,844,2,0),P577L844S2O0.box),((577,844,3,0),P577L844S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP577L839S6O0 : source (577,839,6,0) = some P577L839S6O0.box := by decide +kernel
theorem sourceP577L839S8O0 : source (577,839,8,0) = some P577L839S8O0.box := by decide +kernel
theorem sourceP577L839S10O0 : source (577,839,10,0) = some P577L839S10O0.box := by decide +kernel
theorem sourceP577L841S0O0 : source (577,841,0,0) = some P577L841S0O0.box := by decide +kernel
theorem sourceP577L841S1O0 : source (577,841,1,0) = some P577L841S1O0.box := by decide +kernel
theorem sourceP577L841S2O0 : source (577,841,2,0) = some P577L841S2O0.box := by decide +kernel
theorem sourceP577L841S3O0 : source (577,841,3,0) = some P577L841S3O0.box := by decide +kernel
theorem sourceP577L841S4O0 : source (577,841,4,0) = some P577L841S4O0.box := by decide +kernel
theorem sourceP577L841S5O0 : source (577,841,5,0) = some P577L841S5O0.box := by decide +kernel
theorem sourceP577L841S6O0 : source (577,841,6,0) = some P577L841S6O0.box := by decide +kernel
theorem sourceP577L841S7O0 : source (577,841,7,0) = some P577L841S7O0.box := by decide +kernel
theorem sourceP577L843S0O0 : source (577,843,0,0) = some P577L843S0O0.box := by decide +kernel
theorem sourceP577L844S0O0 : source (577,844,0,0) = some P577L844S0O0.box := by decide +kernel
theorem sourceP577L844S1O0 : source (577,844,1,0) = some P577L844S1O0.box := by decide +kernel
theorem sourceP577L844S2O0 : source (577,844,2,0) = some P577L844S2O0.box := by decide +kernel
theorem sourceP577L844S3O0 : source (577,844,3,0) = some P577L844S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (577,839,6,0) ∨ k = (577,839,8,0) ∨ k = (577,839,10,0) ∨ k = (577,841,0,0) ∨ k = (577,841,1,0) ∨ k = (577,841,2,0) ∨ k = (577,841,3,0) ∨ k = (577,841,4,0) ∨ k = (577,841,5,0) ∨ k = (577,841,6,0) ∨ k = (577,841,7,0) ∨ k = (577,843,0,0) ∨ k = (577,844,0,0) ∨ k = (577,844,1,0) ∨ k = (577,844,2,0) ∨ k = (577,844,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0577.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P577L839S6O0.box = b := Option.some.inj (sourceP577L839S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0011.rowP577L839S6O0 p w inside
  · subst k
    have same : P577L839S8O0.box = b := Option.some.inj (sourceP577L839S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0011.rowP577L839S8O0 p w inside
  · subst k
    have same : P577L839S10O0.box = b := Option.some.inj (sourceP577L839S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0011.rowP577L839S10O0 p w inside
  · subst k
    have same : P577L841S0O0.box = b := Option.some.inj (sourceP577L841S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0011.rowP577L841S0O0 p w inside
  · subst k
    have same : P577L841S1O0.box = b := Option.some.inj (sourceP577L841S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0011.rowP577L841S1O0 p w inside
  · subst k
    have same : P577L841S2O0.box = b := Option.some.inj (sourceP577L841S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0011.rowP577L841S2O0 p w inside
  · subst k
    have same : P577L841S3O0.box = b := Option.some.inj (sourceP577L841S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0011.rowP577L841S3O0 p w inside
  · subst k
    have same : P577L841S4O0.box = b := Option.some.inj (sourceP577L841S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0011.rowP577L841S4O0 p w inside
  · subst k
    have same : P577L841S5O0.box = b := Option.some.inj (sourceP577L841S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0011.rowP577L841S5O0 p w inside
  · subst k
    have same : P577L841S6O0.box = b := Option.some.inj (sourceP577L841S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0011.rowP577L841S6O0 p w inside
  · subst k
    have same : P577L841S7O0.box = b := Option.some.inj (sourceP577L841S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0011.rowP577L841S7O0 p w inside
  · subst k
    have same : P577L843S0O0.box = b := Option.some.inj (sourceP577L843S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0011.rowP577L843S0O0 p w inside
  · subst k
    have same : P577L844S0O0.box = b := Option.some.inj (sourceP577L844S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0011.rowP577L844S0O0 p w inside
  · subst k
    have same : P577L844S1O0.box = b := Option.some.inj (sourceP577L844S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0011.rowP577L844S1O0 p w inside
  · subst k
    have same : P577L844S2O0.box = b := Option.some.inj (sourceP577L844S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0011.rowP577L844S2O0 p w inside
  · subst k
    have same : P577L844S3O0.box = b := Option.some.inj (sourceP577L844S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0011.rowP577L844S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0011
