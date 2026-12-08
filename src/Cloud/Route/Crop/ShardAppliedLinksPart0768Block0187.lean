import Cloud.Route.Crop.AppliedLinksPart0768Block0187
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0187
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,28906,7,0),P768L28906S7O0.box),((768,28906,8,0),P768L28906S8O0.box),((768,28907,2,0),P768L28907S2O0.box),((768,28907,7,0),P768L28907S7O0.box),((768,28907,12,0),P768L28907S12O0.box),((768,28907,13,0),P768L28907S13O0.box),((768,28912,3,0),P768L28912S3O0.box),((768,28912,12,0),P768L28912S12O0.box),((768,28912,13,0),P768L28912S13O0.box),((768,28913,0,0),P768L28913S0O0.box),((768,28913,1,0),P768L28913S1O0.box),((768,28913,3,0),P768L28913S3O0.box),((768,28913,4,0),P768L28913S4O0.box),((768,28914,7,0),P768L28914S7O0.box),((768,28914,8,0),P768L28914S8O0.box),((768,28919,2,0),P768L28919S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L28906S7O0 : source (768,28906,7,0) = some P768L28906S7O0.box := by decide +kernel
theorem sourceP768L28906S8O0 : source (768,28906,8,0) = some P768L28906S8O0.box := by decide +kernel
theorem sourceP768L28907S2O0 : source (768,28907,2,0) = some P768L28907S2O0.box := by decide +kernel
theorem sourceP768L28907S7O0 : source (768,28907,7,0) = some P768L28907S7O0.box := by decide +kernel
theorem sourceP768L28907S12O0 : source (768,28907,12,0) = some P768L28907S12O0.box := by decide +kernel
theorem sourceP768L28907S13O0 : source (768,28907,13,0) = some P768L28907S13O0.box := by decide +kernel
theorem sourceP768L28912S3O0 : source (768,28912,3,0) = some P768L28912S3O0.box := by decide +kernel
theorem sourceP768L28912S12O0 : source (768,28912,12,0) = some P768L28912S12O0.box := by decide +kernel
theorem sourceP768L28912S13O0 : source (768,28912,13,0) = some P768L28912S13O0.box := by decide +kernel
theorem sourceP768L28913S0O0 : source (768,28913,0,0) = some P768L28913S0O0.box := by decide +kernel
theorem sourceP768L28913S1O0 : source (768,28913,1,0) = some P768L28913S1O0.box := by decide +kernel
theorem sourceP768L28913S3O0 : source (768,28913,3,0) = some P768L28913S3O0.box := by decide +kernel
theorem sourceP768L28913S4O0 : source (768,28913,4,0) = some P768L28913S4O0.box := by decide +kernel
theorem sourceP768L28914S7O0 : source (768,28914,7,0) = some P768L28914S7O0.box := by decide +kernel
theorem sourceP768L28914S8O0 : source (768,28914,8,0) = some P768L28914S8O0.box := by decide +kernel
theorem sourceP768L28919S2O0 : source (768,28919,2,0) = some P768L28919S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,28906,7,0) ∨ k = (768,28906,8,0) ∨ k = (768,28907,2,0) ∨ k = (768,28907,7,0) ∨ k = (768,28907,12,0) ∨ k = (768,28907,13,0) ∨ k = (768,28912,3,0) ∨ k = (768,28912,12,0) ∨ k = (768,28912,13,0) ∨ k = (768,28913,0,0) ∨ k = (768,28913,1,0) ∨ k = (768,28913,3,0) ∨ k = (768,28913,4,0) ∨ k = (768,28914,7,0) ∨ k = (768,28914,8,0) ∨ k = (768,28919,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L28906S7O0.box = b := Option.some.inj (sourceP768L28906S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0187.rowP768L28906S7O0 p w inside
  · subst k
    have same : P768L28906S8O0.box = b := Option.some.inj (sourceP768L28906S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0187.rowP768L28906S8O0 p w inside
  · subst k
    have same : P768L28907S2O0.box = b := Option.some.inj (sourceP768L28907S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0187.rowP768L28907S2O0 p w inside
  · subst k
    have same : P768L28907S7O0.box = b := Option.some.inj (sourceP768L28907S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0187.rowP768L28907S7O0 p w inside
  · subst k
    have same : P768L28907S12O0.box = b := Option.some.inj (sourceP768L28907S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0187.rowP768L28907S12O0 p w inside
  · subst k
    have same : P768L28907S13O0.box = b := Option.some.inj (sourceP768L28907S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0187.rowP768L28907S13O0 p w inside
  · subst k
    have same : P768L28912S3O0.box = b := Option.some.inj (sourceP768L28912S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0187.rowP768L28912S3O0 p w inside
  · subst k
    have same : P768L28912S12O0.box = b := Option.some.inj (sourceP768L28912S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0187.rowP768L28912S12O0 p w inside
  · subst k
    have same : P768L28912S13O0.box = b := Option.some.inj (sourceP768L28912S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0187.rowP768L28912S13O0 p w inside
  · subst k
    have same : P768L28913S0O0.box = b := Option.some.inj (sourceP768L28913S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0187.rowP768L28913S0O0 p w inside
  · subst k
    have same : P768L28913S1O0.box = b := Option.some.inj (sourceP768L28913S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0187.rowP768L28913S1O0 p w inside
  · subst k
    have same : P768L28913S3O0.box = b := Option.some.inj (sourceP768L28913S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0187.rowP768L28913S3O0 p w inside
  · subst k
    have same : P768L28913S4O0.box = b := Option.some.inj (sourceP768L28913S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0187.rowP768L28913S4O0 p w inside
  · subst k
    have same : P768L28914S7O0.box = b := Option.some.inj (sourceP768L28914S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0187.rowP768L28914S7O0 p w inside
  · subst k
    have same : P768L28914S8O0.box = b := Option.some.inj (sourceP768L28914S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0187.rowP768L28914S8O0 p w inside
  · subst k
    have same : P768L28919S2O0.box = b := Option.some.inj (sourceP768L28919S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0187.rowP768L28919S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0187
