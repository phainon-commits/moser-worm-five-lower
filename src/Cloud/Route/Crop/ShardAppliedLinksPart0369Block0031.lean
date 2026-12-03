import Cloud.Route.Crop.AppliedLinksPart0369Block0031
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0031
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,5100,0,0),P369L5100S0O0.box),((369,5358,1,0),P369L5358S1O0.box),((369,5358,3,0),P369L5358S3O0.box),((369,5394,0,0),P369L5394S0O0.box),((369,5416,0,0),P369L5416S0O0.box),((369,5448,0,0),P369L5448S0O0.box),((369,5448,3,0),P369L5448S3O0.box),((369,5463,0,0),P369L5463S0O0.box),((369,5463,1,0),P369L5463S1O0.box),((369,5463,2,0),P369L5463S2O0.box),((369,5463,3,0),P369L5463S3O0.box),((369,5463,4,0),P369L5463S4O0.box),((369,5464,0,0),P369L5464S0O0.box),((369,5464,1,0),P369L5464S1O0.box),((369,5464,4,0),P369L5464S4O0.box),((369,5464,5,0),P369L5464S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L5100S0O0 : source (369,5100,0,0) = some P369L5100S0O0.box := by decide +kernel
theorem sourceP369L5358S1O0 : source (369,5358,1,0) = some P369L5358S1O0.box := by decide +kernel
theorem sourceP369L5358S3O0 : source (369,5358,3,0) = some P369L5358S3O0.box := by decide +kernel
theorem sourceP369L5394S0O0 : source (369,5394,0,0) = some P369L5394S0O0.box := by decide +kernel
theorem sourceP369L5416S0O0 : source (369,5416,0,0) = some P369L5416S0O0.box := by decide +kernel
theorem sourceP369L5448S0O0 : source (369,5448,0,0) = some P369L5448S0O0.box := by decide +kernel
theorem sourceP369L5448S3O0 : source (369,5448,3,0) = some P369L5448S3O0.box := by decide +kernel
theorem sourceP369L5463S0O0 : source (369,5463,0,0) = some P369L5463S0O0.box := by decide +kernel
theorem sourceP369L5463S1O0 : source (369,5463,1,0) = some P369L5463S1O0.box := by decide +kernel
theorem sourceP369L5463S2O0 : source (369,5463,2,0) = some P369L5463S2O0.box := by decide +kernel
theorem sourceP369L5463S3O0 : source (369,5463,3,0) = some P369L5463S3O0.box := by decide +kernel
theorem sourceP369L5463S4O0 : source (369,5463,4,0) = some P369L5463S4O0.box := by decide +kernel
theorem sourceP369L5464S0O0 : source (369,5464,0,0) = some P369L5464S0O0.box := by decide +kernel
theorem sourceP369L5464S1O0 : source (369,5464,1,0) = some P369L5464S1O0.box := by decide +kernel
theorem sourceP369L5464S4O0 : source (369,5464,4,0) = some P369L5464S4O0.box := by decide +kernel
theorem sourceP369L5464S5O0 : source (369,5464,5,0) = some P369L5464S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,5100,0,0) ∨ k = (369,5358,1,0) ∨ k = (369,5358,3,0) ∨ k = (369,5394,0,0) ∨ k = (369,5416,0,0) ∨ k = (369,5448,0,0) ∨ k = (369,5448,3,0) ∨ k = (369,5463,0,0) ∨ k = (369,5463,1,0) ∨ k = (369,5463,2,0) ∨ k = (369,5463,3,0) ∨ k = (369,5463,4,0) ∨ k = (369,5464,0,0) ∨ k = (369,5464,1,0) ∨ k = (369,5464,4,0) ∨ k = (369,5464,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L5100S0O0.box = b := Option.some.inj (sourceP369L5100S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0031.rowP369L5100S0O0 p w inside
  · subst k
    have same : P369L5358S1O0.box = b := Option.some.inj (sourceP369L5358S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0031.rowP369L5358S1O0 p w inside
  · subst k
    have same : P369L5358S3O0.box = b := Option.some.inj (sourceP369L5358S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0031.rowP369L5358S3O0 p w inside
  · subst k
    have same : P369L5394S0O0.box = b := Option.some.inj (sourceP369L5394S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0031.rowP369L5394S0O0 p w inside
  · subst k
    have same : P369L5416S0O0.box = b := Option.some.inj (sourceP369L5416S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0031.rowP369L5416S0O0 p w inside
  · subst k
    have same : P369L5448S0O0.box = b := Option.some.inj (sourceP369L5448S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0031.rowP369L5448S0O0 p w inside
  · subst k
    have same : P369L5448S3O0.box = b := Option.some.inj (sourceP369L5448S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0031.rowP369L5448S3O0 p w inside
  · subst k
    have same : P369L5463S0O0.box = b := Option.some.inj (sourceP369L5463S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0031.rowP369L5463S0O0 p w inside
  · subst k
    have same : P369L5463S1O0.box = b := Option.some.inj (sourceP369L5463S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0031.rowP369L5463S1O0 p w inside
  · subst k
    have same : P369L5463S2O0.box = b := Option.some.inj (sourceP369L5463S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0031.rowP369L5463S2O0 p w inside
  · subst k
    have same : P369L5463S3O0.box = b := Option.some.inj (sourceP369L5463S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0031.rowP369L5463S3O0 p w inside
  · subst k
    have same : P369L5463S4O0.box = b := Option.some.inj (sourceP369L5463S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0031.rowP369L5463S4O0 p w inside
  · subst k
    have same : P369L5464S0O0.box = b := Option.some.inj (sourceP369L5464S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0031.rowP369L5464S0O0 p w inside
  · subst k
    have same : P369L5464S1O0.box = b := Option.some.inj (sourceP369L5464S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0031.rowP369L5464S1O0 p w inside
  · subst k
    have same : P369L5464S4O0.box = b := Option.some.inj (sourceP369L5464S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0031.rowP369L5464S4O0 p w inside
  · subst k
    have same : P369L5464S5O0.box = b := Option.some.inj (sourceP369L5464S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0031.rowP369L5464S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0031
