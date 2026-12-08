import Cloud.Route.Crop.AppliedLinksPart0113Block0014
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,1189,1,0),P113L1189S1O0.box),((113,1189,2,0),P113L1189S2O0.box),((113,1189,3,0),P113L1189S3O0.box),((113,1189,4,0),P113L1189S4O0.box),((113,1189,5,0),P113L1189S5O0.box),((113,1189,6,0),P113L1189S6O0.box),((113,1189,7,0),P113L1189S7O0.box),((113,1195,0,0),P113L1195S0O0.box),((113,1211,0,0),P113L1211S0O0.box),((113,1211,2,0),P113L1211S2O0.box),((113,1215,3,0),P113L1215S3O0.box),((113,1216,3,0),P113L1216S3O0.box),((113,1217,1,0),P113L1217S1O0.box),((113,1244,0,0),P113L1244S0O0.box),((113,1244,1,0),P113L1244S1O0.box),((113,1244,2,0),P113L1244S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L1189S1O0 : source (113,1189,1,0) = some P113L1189S1O0.box := by decide +kernel
theorem sourceP113L1189S2O0 : source (113,1189,2,0) = some P113L1189S2O0.box := by decide +kernel
theorem sourceP113L1189S3O0 : source (113,1189,3,0) = some P113L1189S3O0.box := by decide +kernel
theorem sourceP113L1189S4O0 : source (113,1189,4,0) = some P113L1189S4O0.box := by decide +kernel
theorem sourceP113L1189S5O0 : source (113,1189,5,0) = some P113L1189S5O0.box := by decide +kernel
theorem sourceP113L1189S6O0 : source (113,1189,6,0) = some P113L1189S6O0.box := by decide +kernel
theorem sourceP113L1189S7O0 : source (113,1189,7,0) = some P113L1189S7O0.box := by decide +kernel
theorem sourceP113L1195S0O0 : source (113,1195,0,0) = some P113L1195S0O0.box := by decide +kernel
theorem sourceP113L1211S0O0 : source (113,1211,0,0) = some P113L1211S0O0.box := by decide +kernel
theorem sourceP113L1211S2O0 : source (113,1211,2,0) = some P113L1211S2O0.box := by decide +kernel
theorem sourceP113L1215S3O0 : source (113,1215,3,0) = some P113L1215S3O0.box := by decide +kernel
theorem sourceP113L1216S3O0 : source (113,1216,3,0) = some P113L1216S3O0.box := by decide +kernel
theorem sourceP113L1217S1O0 : source (113,1217,1,0) = some P113L1217S1O0.box := by decide +kernel
theorem sourceP113L1244S0O0 : source (113,1244,0,0) = some P113L1244S0O0.box := by decide +kernel
theorem sourceP113L1244S1O0 : source (113,1244,1,0) = some P113L1244S1O0.box := by decide +kernel
theorem sourceP113L1244S2O0 : source (113,1244,2,0) = some P113L1244S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,1189,1,0) ∨ k = (113,1189,2,0) ∨ k = (113,1189,3,0) ∨ k = (113,1189,4,0) ∨ k = (113,1189,5,0) ∨ k = (113,1189,6,0) ∨ k = (113,1189,7,0) ∨ k = (113,1195,0,0) ∨ k = (113,1211,0,0) ∨ k = (113,1211,2,0) ∨ k = (113,1215,3,0) ∨ k = (113,1216,3,0) ∨ k = (113,1217,1,0) ∨ k = (113,1244,0,0) ∨ k = (113,1244,1,0) ∨ k = (113,1244,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L1189S1O0.box = b := Option.some.inj (sourceP113L1189S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0014.rowP113L1189S1O0 p w inside
  · subst k
    have same : P113L1189S2O0.box = b := Option.some.inj (sourceP113L1189S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0014.rowP113L1189S2O0 p w inside
  · subst k
    have same : P113L1189S3O0.box = b := Option.some.inj (sourceP113L1189S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0014.rowP113L1189S3O0 p w inside
  · subst k
    have same : P113L1189S4O0.box = b := Option.some.inj (sourceP113L1189S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0014.rowP113L1189S4O0 p w inside
  · subst k
    have same : P113L1189S5O0.box = b := Option.some.inj (sourceP113L1189S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0014.rowP113L1189S5O0 p w inside
  · subst k
    have same : P113L1189S6O0.box = b := Option.some.inj (sourceP113L1189S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0014.rowP113L1189S6O0 p w inside
  · subst k
    have same : P113L1189S7O0.box = b := Option.some.inj (sourceP113L1189S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0014.rowP113L1189S7O0 p w inside
  · subst k
    have same : P113L1195S0O0.box = b := Option.some.inj (sourceP113L1195S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0014.rowP113L1195S0O0 p w inside
  · subst k
    have same : P113L1211S0O0.box = b := Option.some.inj (sourceP113L1211S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0014.rowP113L1211S0O0 p w inside
  · subst k
    have same : P113L1211S2O0.box = b := Option.some.inj (sourceP113L1211S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0014.rowP113L1211S2O0 p w inside
  · subst k
    have same : P113L1215S3O0.box = b := Option.some.inj (sourceP113L1215S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0014.rowP113L1215S3O0 p w inside
  · subst k
    have same : P113L1216S3O0.box = b := Option.some.inj (sourceP113L1216S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0014.rowP113L1216S3O0 p w inside
  · subst k
    have same : P113L1217S1O0.box = b := Option.some.inj (sourceP113L1217S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0014.rowP113L1217S1O0 p w inside
  · subst k
    have same : P113L1244S0O0.box = b := Option.some.inj (sourceP113L1244S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0014.rowP113L1244S0O0 p w inside
  · subst k
    have same : P113L1244S1O0.box = b := Option.some.inj (sourceP113L1244S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0014.rowP113L1244S1O0 p w inside
  · subst k
    have same : P113L1244S2O0.box = b := Option.some.inj (sourceP113L1244S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0014.rowP113L1244S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0014
