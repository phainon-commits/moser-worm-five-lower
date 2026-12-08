import Cloud.Route.Crop.AppliedLinksPart0113Block0015
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0015
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,1244,3,0),P113L1244S3O0.box),((113,1244,4,0),P113L1244S4O0.box),((113,1255,0,0),P113L1255S0O0.box),((113,1255,1,0),P113L1255S1O0.box),((113,1255,2,0),P113L1255S2O0.box),((113,1255,6,0),P113L1255S6O0.box),((113,1257,3,0),P113L1257S3O0.box),((113,1262,0,0),P113L1262S0O0.box),((113,1262,1,0),P113L1262S1O0.box),((113,1262,2,0),P113L1262S2O0.box),((113,1270,0,0),P113L1270S0O0.box),((113,1270,1,0),P113L1270S1O0.box),((113,1276,0,0),P113L1276S0O0.box),((113,1276,1,0),P113L1276S1O0.box),((113,1276,2,0),P113L1276S2O0.box),((113,1281,0,0),P113L1281S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L1244S3O0 : source (113,1244,3,0) = some P113L1244S3O0.box := by decide +kernel
theorem sourceP113L1244S4O0 : source (113,1244,4,0) = some P113L1244S4O0.box := by decide +kernel
theorem sourceP113L1255S0O0 : source (113,1255,0,0) = some P113L1255S0O0.box := by decide +kernel
theorem sourceP113L1255S1O0 : source (113,1255,1,0) = some P113L1255S1O0.box := by decide +kernel
theorem sourceP113L1255S2O0 : source (113,1255,2,0) = some P113L1255S2O0.box := by decide +kernel
theorem sourceP113L1255S6O0 : source (113,1255,6,0) = some P113L1255S6O0.box := by decide +kernel
theorem sourceP113L1257S3O0 : source (113,1257,3,0) = some P113L1257S3O0.box := by decide +kernel
theorem sourceP113L1262S0O0 : source (113,1262,0,0) = some P113L1262S0O0.box := by decide +kernel
theorem sourceP113L1262S1O0 : source (113,1262,1,0) = some P113L1262S1O0.box := by decide +kernel
theorem sourceP113L1262S2O0 : source (113,1262,2,0) = some P113L1262S2O0.box := by decide +kernel
theorem sourceP113L1270S0O0 : source (113,1270,0,0) = some P113L1270S0O0.box := by decide +kernel
theorem sourceP113L1270S1O0 : source (113,1270,1,0) = some P113L1270S1O0.box := by decide +kernel
theorem sourceP113L1276S0O0 : source (113,1276,0,0) = some P113L1276S0O0.box := by decide +kernel
theorem sourceP113L1276S1O0 : source (113,1276,1,0) = some P113L1276S1O0.box := by decide +kernel
theorem sourceP113L1276S2O0 : source (113,1276,2,0) = some P113L1276S2O0.box := by decide +kernel
theorem sourceP113L1281S0O0 : source (113,1281,0,0) = some P113L1281S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,1244,3,0) ∨ k = (113,1244,4,0) ∨ k = (113,1255,0,0) ∨ k = (113,1255,1,0) ∨ k = (113,1255,2,0) ∨ k = (113,1255,6,0) ∨ k = (113,1257,3,0) ∨ k = (113,1262,0,0) ∨ k = (113,1262,1,0) ∨ k = (113,1262,2,0) ∨ k = (113,1270,0,0) ∨ k = (113,1270,1,0) ∨ k = (113,1276,0,0) ∨ k = (113,1276,1,0) ∨ k = (113,1276,2,0) ∨ k = (113,1281,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L1244S3O0.box = b := Option.some.inj (sourceP113L1244S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0015.rowP113L1244S3O0 p w inside
  · subst k
    have same : P113L1244S4O0.box = b := Option.some.inj (sourceP113L1244S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0015.rowP113L1244S4O0 p w inside
  · subst k
    have same : P113L1255S0O0.box = b := Option.some.inj (sourceP113L1255S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0015.rowP113L1255S0O0 p w inside
  · subst k
    have same : P113L1255S1O0.box = b := Option.some.inj (sourceP113L1255S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0015.rowP113L1255S1O0 p w inside
  · subst k
    have same : P113L1255S2O0.box = b := Option.some.inj (sourceP113L1255S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0015.rowP113L1255S2O0 p w inside
  · subst k
    have same : P113L1255S6O0.box = b := Option.some.inj (sourceP113L1255S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0015.rowP113L1255S6O0 p w inside
  · subst k
    have same : P113L1257S3O0.box = b := Option.some.inj (sourceP113L1257S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0015.rowP113L1257S3O0 p w inside
  · subst k
    have same : P113L1262S0O0.box = b := Option.some.inj (sourceP113L1262S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0015.rowP113L1262S0O0 p w inside
  · subst k
    have same : P113L1262S1O0.box = b := Option.some.inj (sourceP113L1262S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0015.rowP113L1262S1O0 p w inside
  · subst k
    have same : P113L1262S2O0.box = b := Option.some.inj (sourceP113L1262S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0015.rowP113L1262S2O0 p w inside
  · subst k
    have same : P113L1270S0O0.box = b := Option.some.inj (sourceP113L1270S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0015.rowP113L1270S0O0 p w inside
  · subst k
    have same : P113L1270S1O0.box = b := Option.some.inj (sourceP113L1270S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0015.rowP113L1270S1O0 p w inside
  · subst k
    have same : P113L1276S0O0.box = b := Option.some.inj (sourceP113L1276S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0015.rowP113L1276S0O0 p w inside
  · subst k
    have same : P113L1276S1O0.box = b := Option.some.inj (sourceP113L1276S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0015.rowP113L1276S1O0 p w inside
  · subst k
    have same : P113L1276S2O0.box = b := Option.some.inj (sourceP113L1276S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0015.rowP113L1276S2O0 p w inside
  · subst k
    have same : P113L1281S0O0.box = b := Option.some.inj (sourceP113L1281S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0015.rowP113L1281S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0015
