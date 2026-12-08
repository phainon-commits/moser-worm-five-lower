import Cloud.Route.Crop.AppliedLinksPart0113Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,315,0,0),P113L315S0O0.box),((113,315,1,0),P113L315S1O0.box),((113,326,6,0),P113L326S6O0.box),((113,326,14,0),P113L326S14O0.box),((113,326,20,0),P113L326S20O0.box),((113,326,23,0),P113L326S23O0.box),((113,326,27,0),P113L326S27O0.box),((113,345,1,0),P113L345S1O0.box),((113,345,2,0),P113L345S2O0.box),((113,345,3,0),P113L345S3O0.box),((113,361,1,0),P113L361S1O0.box),((113,368,2,0),P113L368S2O0.box),((113,371,8,0),P113L371S8O0.box),((113,371,9,0),P113L371S9O0.box),((113,373,2,0),P113L373S2O0.box),((113,378,0,0),P113L378S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L315S0O0 : source (113,315,0,0) = some P113L315S0O0.box := by decide +kernel
theorem sourceP113L315S1O0 : source (113,315,1,0) = some P113L315S1O0.box := by decide +kernel
theorem sourceP113L326S6O0 : source (113,326,6,0) = some P113L326S6O0.box := by decide +kernel
theorem sourceP113L326S14O0 : source (113,326,14,0) = some P113L326S14O0.box := by decide +kernel
theorem sourceP113L326S20O0 : source (113,326,20,0) = some P113L326S20O0.box := by decide +kernel
theorem sourceP113L326S23O0 : source (113,326,23,0) = some P113L326S23O0.box := by decide +kernel
theorem sourceP113L326S27O0 : source (113,326,27,0) = some P113L326S27O0.box := by decide +kernel
theorem sourceP113L345S1O0 : source (113,345,1,0) = some P113L345S1O0.box := by decide +kernel
theorem sourceP113L345S2O0 : source (113,345,2,0) = some P113L345S2O0.box := by decide +kernel
theorem sourceP113L345S3O0 : source (113,345,3,0) = some P113L345S3O0.box := by decide +kernel
theorem sourceP113L361S1O0 : source (113,361,1,0) = some P113L361S1O0.box := by decide +kernel
theorem sourceP113L368S2O0 : source (113,368,2,0) = some P113L368S2O0.box := by decide +kernel
theorem sourceP113L371S8O0 : source (113,371,8,0) = some P113L371S8O0.box := by decide +kernel
theorem sourceP113L371S9O0 : source (113,371,9,0) = some P113L371S9O0.box := by decide +kernel
theorem sourceP113L373S2O0 : source (113,373,2,0) = some P113L373S2O0.box := by decide +kernel
theorem sourceP113L378S0O0 : source (113,378,0,0) = some P113L378S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,315,0,0) ∨ k = (113,315,1,0) ∨ k = (113,326,6,0) ∨ k = (113,326,14,0) ∨ k = (113,326,20,0) ∨ k = (113,326,23,0) ∨ k = (113,326,27,0) ∨ k = (113,345,1,0) ∨ k = (113,345,2,0) ∨ k = (113,345,3,0) ∨ k = (113,361,1,0) ∨ k = (113,368,2,0) ∨ k = (113,371,8,0) ∨ k = (113,371,9,0) ∨ k = (113,373,2,0) ∨ k = (113,378,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L315S0O0.box = b := Option.some.inj (sourceP113L315S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0005.rowP113L315S0O0 p w inside
  · subst k
    have same : P113L315S1O0.box = b := Option.some.inj (sourceP113L315S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0005.rowP113L315S1O0 p w inside
  · subst k
    have same : P113L326S6O0.box = b := Option.some.inj (sourceP113L326S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0005.rowP113L326S6O0 p w inside
  · subst k
    have same : P113L326S14O0.box = b := Option.some.inj (sourceP113L326S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0005.rowP113L326S14O0 p w inside
  · subst k
    have same : P113L326S20O0.box = b := Option.some.inj (sourceP113L326S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0005.rowP113L326S20O0 p w inside
  · subst k
    have same : P113L326S23O0.box = b := Option.some.inj (sourceP113L326S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0005.rowP113L326S23O0 p w inside
  · subst k
    have same : P113L326S27O0.box = b := Option.some.inj (sourceP113L326S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0005.rowP113L326S27O0 p w inside
  · subst k
    have same : P113L345S1O0.box = b := Option.some.inj (sourceP113L345S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0005.rowP113L345S1O0 p w inside
  · subst k
    have same : P113L345S2O0.box = b := Option.some.inj (sourceP113L345S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0005.rowP113L345S2O0 p w inside
  · subst k
    have same : P113L345S3O0.box = b := Option.some.inj (sourceP113L345S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0005.rowP113L345S3O0 p w inside
  · subst k
    have same : P113L361S1O0.box = b := Option.some.inj (sourceP113L361S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0005.rowP113L361S1O0 p w inside
  · subst k
    have same : P113L368S2O0.box = b := Option.some.inj (sourceP113L368S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0005.rowP113L368S2O0 p w inside
  · subst k
    have same : P113L371S8O0.box = b := Option.some.inj (sourceP113L371S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0005.rowP113L371S8O0 p w inside
  · subst k
    have same : P113L371S9O0.box = b := Option.some.inj (sourceP113L371S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0005.rowP113L371S9O0 p w inside
  · subst k
    have same : P113L373S2O0.box = b := Option.some.inj (sourceP113L373S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0005.rowP113L373S2O0 p w inside
  · subst k
    have same : P113L378S0O0.box = b := Option.some.inj (sourceP113L378S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0005.rowP113L378S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0005
