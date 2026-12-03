import Cloud.Route.Crop.AppliedLinksPart0398Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0398Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((398,937,0,0),P398L937S0O0.box),((398,967,0,0),P398L967S0O0.box),((398,967,1,0),P398L967S1O0.box),((398,967,2,0),P398L967S2O0.box),((398,967,3,0),P398L967S3O0.box),((398,967,4,0),P398L967S4O0.box),((398,967,5,0),P398L967S5O0.box),((398,967,6,0),P398L967S6O0.box),((398,967,7,0),P398L967S7O0.box),((398,967,8,0),P398L967S8O0.box),((398,1105,0,0),P398L1105S0O0.box),((398,1105,1,0),P398L1105S1O0.box),((398,1105,2,0),P398L1105S2O0.box),((398,1137,0,0),P398L1137S0O0.box),((398,1137,1,0),P398L1137S1O0.box),((398,1137,2,0),P398L1137S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP398L937S0O0 : source (398,937,0,0) = some P398L937S0O0.box := by decide +kernel
theorem sourceP398L967S0O0 : source (398,967,0,0) = some P398L967S0O0.box := by decide +kernel
theorem sourceP398L967S1O0 : source (398,967,1,0) = some P398L967S1O0.box := by decide +kernel
theorem sourceP398L967S2O0 : source (398,967,2,0) = some P398L967S2O0.box := by decide +kernel
theorem sourceP398L967S3O0 : source (398,967,3,0) = some P398L967S3O0.box := by decide +kernel
theorem sourceP398L967S4O0 : source (398,967,4,0) = some P398L967S4O0.box := by decide +kernel
theorem sourceP398L967S5O0 : source (398,967,5,0) = some P398L967S5O0.box := by decide +kernel
theorem sourceP398L967S6O0 : source (398,967,6,0) = some P398L967S6O0.box := by decide +kernel
theorem sourceP398L967S7O0 : source (398,967,7,0) = some P398L967S7O0.box := by decide +kernel
theorem sourceP398L967S8O0 : source (398,967,8,0) = some P398L967S8O0.box := by decide +kernel
theorem sourceP398L1105S0O0 : source (398,1105,0,0) = some P398L1105S0O0.box := by decide +kernel
theorem sourceP398L1105S1O0 : source (398,1105,1,0) = some P398L1105S1O0.box := by decide +kernel
theorem sourceP398L1105S2O0 : source (398,1105,2,0) = some P398L1105S2O0.box := by decide +kernel
theorem sourceP398L1137S0O0 : source (398,1137,0,0) = some P398L1137S0O0.box := by decide +kernel
theorem sourceP398L1137S1O0 : source (398,1137,1,0) = some P398L1137S1O0.box := by decide +kernel
theorem sourceP398L1137S2O0 : source (398,1137,2,0) = some P398L1137S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (398,937,0,0) ∨ k = (398,967,0,0) ∨ k = (398,967,1,0) ∨ k = (398,967,2,0) ∨ k = (398,967,3,0) ∨ k = (398,967,4,0) ∨ k = (398,967,5,0) ∨ k = (398,967,6,0) ∨ k = (398,967,7,0) ∨ k = (398,967,8,0) ∨ k = (398,1105,0,0) ∨ k = (398,1105,1,0) ∨ k = (398,1105,2,0) ∨ k = (398,1137,0,0) ∨ k = (398,1137,1,0) ∨ k = (398,1137,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0398.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P398L937S0O0.box = b := Option.some.inj (sourceP398L937S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0001.rowP398L937S0O0 p w inside
  · subst k
    have same : P398L967S0O0.box = b := Option.some.inj (sourceP398L967S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0001.rowP398L967S0O0 p w inside
  · subst k
    have same : P398L967S1O0.box = b := Option.some.inj (sourceP398L967S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0001.rowP398L967S1O0 p w inside
  · subst k
    have same : P398L967S2O0.box = b := Option.some.inj (sourceP398L967S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0001.rowP398L967S2O0 p w inside
  · subst k
    have same : P398L967S3O0.box = b := Option.some.inj (sourceP398L967S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0001.rowP398L967S3O0 p w inside
  · subst k
    have same : P398L967S4O0.box = b := Option.some.inj (sourceP398L967S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0001.rowP398L967S4O0 p w inside
  · subst k
    have same : P398L967S5O0.box = b := Option.some.inj (sourceP398L967S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0001.rowP398L967S5O0 p w inside
  · subst k
    have same : P398L967S6O0.box = b := Option.some.inj (sourceP398L967S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0001.rowP398L967S6O0 p w inside
  · subst k
    have same : P398L967S7O0.box = b := Option.some.inj (sourceP398L967S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0001.rowP398L967S7O0 p w inside
  · subst k
    have same : P398L967S8O0.box = b := Option.some.inj (sourceP398L967S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0001.rowP398L967S8O0 p w inside
  · subst k
    have same : P398L1105S0O0.box = b := Option.some.inj (sourceP398L1105S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0001.rowP398L1105S0O0 p w inside
  · subst k
    have same : P398L1105S1O0.box = b := Option.some.inj (sourceP398L1105S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0001.rowP398L1105S1O0 p w inside
  · subst k
    have same : P398L1105S2O0.box = b := Option.some.inj (sourceP398L1105S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0001.rowP398L1105S2O0 p w inside
  · subst k
    have same : P398L1137S0O0.box = b := Option.some.inj (sourceP398L1137S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0001.rowP398L1137S0O0 p w inside
  · subst k
    have same : P398L1137S1O0.box = b := Option.some.inj (sourceP398L1137S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0001.rowP398L1137S1O0 p w inside
  · subst k
    have same : P398L1137S2O0.box = b := Option.some.inj (sourceP398L1137S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0001.rowP398L1137S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0398Block0001
