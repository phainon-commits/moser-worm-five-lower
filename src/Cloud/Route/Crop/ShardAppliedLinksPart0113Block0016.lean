import Cloud.Route.Crop.AppliedLinksPart0113Block0016
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0016
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,1281,1,0),P113L1281S1O0.box),((113,1295,1,0),P113L1295S1O0.box),((113,1295,2,0),P113L1295S2O0.box),((113,1295,3,0),P113L1295S3O0.box),((113,1295,4,0),P113L1295S4O0.box),((113,1297,0,0),P113L1297S0O0.box),((113,1298,3,0),P113L1298S3O0.box),((113,1298,4,0),P113L1298S4O0.box),((113,1298,5,0),P113L1298S5O0.box),((113,1298,6,0),P113L1298S6O0.box),((113,1298,7,0),P113L1298S7O0.box),((113,1298,8,0),P113L1298S8O0.box),((113,1298,9,0),P113L1298S9O0.box),((113,1305,0,0),P113L1305S0O0.box),((113,1305,1,0),P113L1305S1O0.box),((113,1305,2,0),P113L1305S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L1281S1O0 : source (113,1281,1,0) = some P113L1281S1O0.box := by decide +kernel
theorem sourceP113L1295S1O0 : source (113,1295,1,0) = some P113L1295S1O0.box := by decide +kernel
theorem sourceP113L1295S2O0 : source (113,1295,2,0) = some P113L1295S2O0.box := by decide +kernel
theorem sourceP113L1295S3O0 : source (113,1295,3,0) = some P113L1295S3O0.box := by decide +kernel
theorem sourceP113L1295S4O0 : source (113,1295,4,0) = some P113L1295S4O0.box := by decide +kernel
theorem sourceP113L1297S0O0 : source (113,1297,0,0) = some P113L1297S0O0.box := by decide +kernel
theorem sourceP113L1298S3O0 : source (113,1298,3,0) = some P113L1298S3O0.box := by decide +kernel
theorem sourceP113L1298S4O0 : source (113,1298,4,0) = some P113L1298S4O0.box := by decide +kernel
theorem sourceP113L1298S5O0 : source (113,1298,5,0) = some P113L1298S5O0.box := by decide +kernel
theorem sourceP113L1298S6O0 : source (113,1298,6,0) = some P113L1298S6O0.box := by decide +kernel
theorem sourceP113L1298S7O0 : source (113,1298,7,0) = some P113L1298S7O0.box := by decide +kernel
theorem sourceP113L1298S8O0 : source (113,1298,8,0) = some P113L1298S8O0.box := by decide +kernel
theorem sourceP113L1298S9O0 : source (113,1298,9,0) = some P113L1298S9O0.box := by decide +kernel
theorem sourceP113L1305S0O0 : source (113,1305,0,0) = some P113L1305S0O0.box := by decide +kernel
theorem sourceP113L1305S1O0 : source (113,1305,1,0) = some P113L1305S1O0.box := by decide +kernel
theorem sourceP113L1305S2O0 : source (113,1305,2,0) = some P113L1305S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,1281,1,0) ∨ k = (113,1295,1,0) ∨ k = (113,1295,2,0) ∨ k = (113,1295,3,0) ∨ k = (113,1295,4,0) ∨ k = (113,1297,0,0) ∨ k = (113,1298,3,0) ∨ k = (113,1298,4,0) ∨ k = (113,1298,5,0) ∨ k = (113,1298,6,0) ∨ k = (113,1298,7,0) ∨ k = (113,1298,8,0) ∨ k = (113,1298,9,0) ∨ k = (113,1305,0,0) ∨ k = (113,1305,1,0) ∨ k = (113,1305,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L1281S1O0.box = b := Option.some.inj (sourceP113L1281S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0016.rowP113L1281S1O0 p w inside
  · subst k
    have same : P113L1295S1O0.box = b := Option.some.inj (sourceP113L1295S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0016.rowP113L1295S1O0 p w inside
  · subst k
    have same : P113L1295S2O0.box = b := Option.some.inj (sourceP113L1295S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0016.rowP113L1295S2O0 p w inside
  · subst k
    have same : P113L1295S3O0.box = b := Option.some.inj (sourceP113L1295S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0016.rowP113L1295S3O0 p w inside
  · subst k
    have same : P113L1295S4O0.box = b := Option.some.inj (sourceP113L1295S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0016.rowP113L1295S4O0 p w inside
  · subst k
    have same : P113L1297S0O0.box = b := Option.some.inj (sourceP113L1297S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0016.rowP113L1297S0O0 p w inside
  · subst k
    have same : P113L1298S3O0.box = b := Option.some.inj (sourceP113L1298S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0016.rowP113L1298S3O0 p w inside
  · subst k
    have same : P113L1298S4O0.box = b := Option.some.inj (sourceP113L1298S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0016.rowP113L1298S4O0 p w inside
  · subst k
    have same : P113L1298S5O0.box = b := Option.some.inj (sourceP113L1298S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0016.rowP113L1298S5O0 p w inside
  · subst k
    have same : P113L1298S6O0.box = b := Option.some.inj (sourceP113L1298S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0016.rowP113L1298S6O0 p w inside
  · subst k
    have same : P113L1298S7O0.box = b := Option.some.inj (sourceP113L1298S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0016.rowP113L1298S7O0 p w inside
  · subst k
    have same : P113L1298S8O0.box = b := Option.some.inj (sourceP113L1298S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0016.rowP113L1298S8O0 p w inside
  · subst k
    have same : P113L1298S9O0.box = b := Option.some.inj (sourceP113L1298S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0016.rowP113L1298S9O0 p w inside
  · subst k
    have same : P113L1305S0O0.box = b := Option.some.inj (sourceP113L1305S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0016.rowP113L1305S0O0 p w inside
  · subst k
    have same : P113L1305S1O0.box = b := Option.some.inj (sourceP113L1305S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0016.rowP113L1305S1O0 p w inside
  · subst k
    have same : P113L1305S2O0.box = b := Option.some.inj (sourceP113L1305S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0016.rowP113L1305S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0016
