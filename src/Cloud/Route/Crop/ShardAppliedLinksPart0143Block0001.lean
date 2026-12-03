import Cloud.Route.Crop.AppliedLinksPart0143Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0143Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((143,1173,2,0),P143L1173S2O0.box),((143,1173,3,0),P143L1173S3O0.box),((143,1268,0,0),P143L1268S0O0.box),((143,1268,1,0),P143L1268S1O0.box),((143,1331,0,0),P143L1331S0O0.box),((143,1331,3,0),P143L1331S3O0.box),((143,1331,4,0),P143L1331S4O0.box),((143,1689,0,0),P143L1689S0O0.box),((143,1689,1,0),P143L1689S1O0.box),((143,1689,2,0),P143L1689S2O0.box),((143,1689,3,0),P143L1689S3O0.box),((143,1844,0,0),P143L1844S0O0.box),((143,1844,3,0),P143L1844S3O0.box),((143,1844,4,0),P143L1844S4O0.box),((143,1844,5,0),P143L1844S5O0.box),((143,1844,6,0),P143L1844S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP143L1173S2O0 : source (143,1173,2,0) = some P143L1173S2O0.box := by decide +kernel
theorem sourceP143L1173S3O0 : source (143,1173,3,0) = some P143L1173S3O0.box := by decide +kernel
theorem sourceP143L1268S0O0 : source (143,1268,0,0) = some P143L1268S0O0.box := by decide +kernel
theorem sourceP143L1268S1O0 : source (143,1268,1,0) = some P143L1268S1O0.box := by decide +kernel
theorem sourceP143L1331S0O0 : source (143,1331,0,0) = some P143L1331S0O0.box := by decide +kernel
theorem sourceP143L1331S3O0 : source (143,1331,3,0) = some P143L1331S3O0.box := by decide +kernel
theorem sourceP143L1331S4O0 : source (143,1331,4,0) = some P143L1331S4O0.box := by decide +kernel
theorem sourceP143L1689S0O0 : source (143,1689,0,0) = some P143L1689S0O0.box := by decide +kernel
theorem sourceP143L1689S1O0 : source (143,1689,1,0) = some P143L1689S1O0.box := by decide +kernel
theorem sourceP143L1689S2O0 : source (143,1689,2,0) = some P143L1689S2O0.box := by decide +kernel
theorem sourceP143L1689S3O0 : source (143,1689,3,0) = some P143L1689S3O0.box := by decide +kernel
theorem sourceP143L1844S0O0 : source (143,1844,0,0) = some P143L1844S0O0.box := by decide +kernel
theorem sourceP143L1844S3O0 : source (143,1844,3,0) = some P143L1844S3O0.box := by decide +kernel
theorem sourceP143L1844S4O0 : source (143,1844,4,0) = some P143L1844S4O0.box := by decide +kernel
theorem sourceP143L1844S5O0 : source (143,1844,5,0) = some P143L1844S5O0.box := by decide +kernel
theorem sourceP143L1844S6O0 : source (143,1844,6,0) = some P143L1844S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (143,1173,2,0) ∨ k = (143,1173,3,0) ∨ k = (143,1268,0,0) ∨ k = (143,1268,1,0) ∨ k = (143,1331,0,0) ∨ k = (143,1331,3,0) ∨ k = (143,1331,4,0) ∨ k = (143,1689,0,0) ∨ k = (143,1689,1,0) ∨ k = (143,1689,2,0) ∨ k = (143,1689,3,0) ∨ k = (143,1844,0,0) ∨ k = (143,1844,3,0) ∨ k = (143,1844,4,0) ∨ k = (143,1844,5,0) ∨ k = (143,1844,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0143.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P143L1173S2O0.box = b := Option.some.inj (sourceP143L1173S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0001.rowP143L1173S2O0 p w inside
  · subst k
    have same : P143L1173S3O0.box = b := Option.some.inj (sourceP143L1173S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0001.rowP143L1173S3O0 p w inside
  · subst k
    have same : P143L1268S0O0.box = b := Option.some.inj (sourceP143L1268S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0001.rowP143L1268S0O0 p w inside
  · subst k
    have same : P143L1268S1O0.box = b := Option.some.inj (sourceP143L1268S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0001.rowP143L1268S1O0 p w inside
  · subst k
    have same : P143L1331S0O0.box = b := Option.some.inj (sourceP143L1331S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0001.rowP143L1331S0O0 p w inside
  · subst k
    have same : P143L1331S3O0.box = b := Option.some.inj (sourceP143L1331S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0001.rowP143L1331S3O0 p w inside
  · subst k
    have same : P143L1331S4O0.box = b := Option.some.inj (sourceP143L1331S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0001.rowP143L1331S4O0 p w inside
  · subst k
    have same : P143L1689S0O0.box = b := Option.some.inj (sourceP143L1689S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0001.rowP143L1689S0O0 p w inside
  · subst k
    have same : P143L1689S1O0.box = b := Option.some.inj (sourceP143L1689S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0001.rowP143L1689S1O0 p w inside
  · subst k
    have same : P143L1689S2O0.box = b := Option.some.inj (sourceP143L1689S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0001.rowP143L1689S2O0 p w inside
  · subst k
    have same : P143L1689S3O0.box = b := Option.some.inj (sourceP143L1689S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0001.rowP143L1689S3O0 p w inside
  · subst k
    have same : P143L1844S0O0.box = b := Option.some.inj (sourceP143L1844S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0001.rowP143L1844S0O0 p w inside
  · subst k
    have same : P143L1844S3O0.box = b := Option.some.inj (sourceP143L1844S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0001.rowP143L1844S3O0 p w inside
  · subst k
    have same : P143L1844S4O0.box = b := Option.some.inj (sourceP143L1844S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0001.rowP143L1844S4O0 p w inside
  · subst k
    have same : P143L1844S5O0.box = b := Option.some.inj (sourceP143L1844S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0001.rowP143L1844S5O0 p w inside
  · subst k
    have same : P143L1844S6O0.box = b := Option.some.inj (sourceP143L1844S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0001.rowP143L1844S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0143Block0001
