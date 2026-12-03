import Cloud.Route.Crop.AppliedLinksPart0143Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0143Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((143,1844,7,0),P143L1844S7O0.box),((143,1895,0,0),P143L1895S0O0.box),((143,1895,1,0),P143L1895S1O0.box),((143,1895,2,0),P143L1895S2O0.box),((143,1895,4,0),P143L1895S4O0.box),((143,1895,6,0),P143L1895S6O0.box),((143,1895,8,0),P143L1895S8O0.box),((143,1895,10,0),P143L1895S10O0.box),((143,1895,12,0),P143L1895S12O0.box),((143,1896,1,0),P143L1896S1O0.box),((143,2357,0,0),P143L2357S0O0.box),((143,2357,1,0),P143L2357S1O0.box),((143,2357,2,0),P143L2357S2O0.box),((143,2357,3,0),P143L2357S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP143L1844S7O0 : source (143,1844,7,0) = some P143L1844S7O0.box := by decide +kernel
theorem sourceP143L1895S0O0 : source (143,1895,0,0) = some P143L1895S0O0.box := by decide +kernel
theorem sourceP143L1895S1O0 : source (143,1895,1,0) = some P143L1895S1O0.box := by decide +kernel
theorem sourceP143L1895S2O0 : source (143,1895,2,0) = some P143L1895S2O0.box := by decide +kernel
theorem sourceP143L1895S4O0 : source (143,1895,4,0) = some P143L1895S4O0.box := by decide +kernel
theorem sourceP143L1895S6O0 : source (143,1895,6,0) = some P143L1895S6O0.box := by decide +kernel
theorem sourceP143L1895S8O0 : source (143,1895,8,0) = some P143L1895S8O0.box := by decide +kernel
theorem sourceP143L1895S10O0 : source (143,1895,10,0) = some P143L1895S10O0.box := by decide +kernel
theorem sourceP143L1895S12O0 : source (143,1895,12,0) = some P143L1895S12O0.box := by decide +kernel
theorem sourceP143L1896S1O0 : source (143,1896,1,0) = some P143L1896S1O0.box := by decide +kernel
theorem sourceP143L2357S0O0 : source (143,2357,0,0) = some P143L2357S0O0.box := by decide +kernel
theorem sourceP143L2357S1O0 : source (143,2357,1,0) = some P143L2357S1O0.box := by decide +kernel
theorem sourceP143L2357S2O0 : source (143,2357,2,0) = some P143L2357S2O0.box := by decide +kernel
theorem sourceP143L2357S3O0 : source (143,2357,3,0) = some P143L2357S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (143,1844,7,0) ∨ k = (143,1895,0,0) ∨ k = (143,1895,1,0) ∨ k = (143,1895,2,0) ∨ k = (143,1895,4,0) ∨ k = (143,1895,6,0) ∨ k = (143,1895,8,0) ∨ k = (143,1895,10,0) ∨ k = (143,1895,12,0) ∨ k = (143,1896,1,0) ∨ k = (143,2357,0,0) ∨ k = (143,2357,1,0) ∨ k = (143,2357,2,0) ∨ k = (143,2357,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0143.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
  · subst k
    have same : P143L1844S7O0.box = b := Option.some.inj (sourceP143L1844S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0002.rowP143L1844S7O0 p w inside
  · subst k
    have same : P143L1895S0O0.box = b := Option.some.inj (sourceP143L1895S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0002.rowP143L1895S0O0 p w inside
  · subst k
    have same : P143L1895S1O0.box = b := Option.some.inj (sourceP143L1895S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0002.rowP143L1895S1O0 p w inside
  · subst k
    have same : P143L1895S2O0.box = b := Option.some.inj (sourceP143L1895S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0002.rowP143L1895S2O0 p w inside
  · subst k
    have same : P143L1895S4O0.box = b := Option.some.inj (sourceP143L1895S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0002.rowP143L1895S4O0 p w inside
  · subst k
    have same : P143L1895S6O0.box = b := Option.some.inj (sourceP143L1895S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0002.rowP143L1895S6O0 p w inside
  · subst k
    have same : P143L1895S8O0.box = b := Option.some.inj (sourceP143L1895S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0002.rowP143L1895S8O0 p w inside
  · subst k
    have same : P143L1895S10O0.box = b := Option.some.inj (sourceP143L1895S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0002.rowP143L1895S10O0 p w inside
  · subst k
    have same : P143L1895S12O0.box = b := Option.some.inj (sourceP143L1895S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0002.rowP143L1895S12O0 p w inside
  · subst k
    have same : P143L1896S1O0.box = b := Option.some.inj (sourceP143L1896S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0002.rowP143L1896S1O0 p w inside
  · subst k
    have same : P143L2357S0O0.box = b := Option.some.inj (sourceP143L2357S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0002.rowP143L2357S0O0 p w inside
  · subst k
    have same : P143L2357S1O0.box = b := Option.some.inj (sourceP143L2357S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0002.rowP143L2357S1O0 p w inside
  · subst k
    have same : P143L2357S2O0.box = b := Option.some.inj (sourceP143L2357S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0002.rowP143L2357S2O0 p w inside
  · subst k
    have same : P143L2357S3O0.box = b := Option.some.inj (sourceP143L2357S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0002.rowP143L2357S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0143Block0002
