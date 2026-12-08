import Cloud.Route.Crop.AppliedLinksPart0256Block0016
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0016
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,7957,0,0),P256L7957S0O0.box),((256,7957,1,0),P256L7957S1O0.box),((256,7957,2,0),P256L7957S2O0.box),((256,7957,3,0),P256L7957S3O0.box),((256,7966,0,0),P256L7966S0O0.box),((256,7966,1,0),P256L7966S1O0.box),((256,7966,2,0),P256L7966S2O0.box),((256,7966,3,0),P256L7966S3O0.box),((256,7966,4,0),P256L7966S4O0.box),((256,7971,0,0),P256L7971S0O0.box),((256,7971,1,0),P256L7971S1O0.box),((256,7971,2,0),P256L7971S2O0.box),((256,7971,3,0),P256L7971S3O0.box),((256,7971,4,0),P256L7971S4O0.box),((256,7987,3,0),P256L7987S3O0.box),((256,7989,0,0),P256L7989S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L7957S0O0 : source (256,7957,0,0) = some P256L7957S0O0.box := by decide +kernel
theorem sourceP256L7957S1O0 : source (256,7957,1,0) = some P256L7957S1O0.box := by decide +kernel
theorem sourceP256L7957S2O0 : source (256,7957,2,0) = some P256L7957S2O0.box := by decide +kernel
theorem sourceP256L7957S3O0 : source (256,7957,3,0) = some P256L7957S3O0.box := by decide +kernel
theorem sourceP256L7966S0O0 : source (256,7966,0,0) = some P256L7966S0O0.box := by decide +kernel
theorem sourceP256L7966S1O0 : source (256,7966,1,0) = some P256L7966S1O0.box := by decide +kernel
theorem sourceP256L7966S2O0 : source (256,7966,2,0) = some P256L7966S2O0.box := by decide +kernel
theorem sourceP256L7966S3O0 : source (256,7966,3,0) = some P256L7966S3O0.box := by decide +kernel
theorem sourceP256L7966S4O0 : source (256,7966,4,0) = some P256L7966S4O0.box := by decide +kernel
theorem sourceP256L7971S0O0 : source (256,7971,0,0) = some P256L7971S0O0.box := by decide +kernel
theorem sourceP256L7971S1O0 : source (256,7971,1,0) = some P256L7971S1O0.box := by decide +kernel
theorem sourceP256L7971S2O0 : source (256,7971,2,0) = some P256L7971S2O0.box := by decide +kernel
theorem sourceP256L7971S3O0 : source (256,7971,3,0) = some P256L7971S3O0.box := by decide +kernel
theorem sourceP256L7971S4O0 : source (256,7971,4,0) = some P256L7971S4O0.box := by decide +kernel
theorem sourceP256L7987S3O0 : source (256,7987,3,0) = some P256L7987S3O0.box := by decide +kernel
theorem sourceP256L7989S0O0 : source (256,7989,0,0) = some P256L7989S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,7957,0,0) ∨ k = (256,7957,1,0) ∨ k = (256,7957,2,0) ∨ k = (256,7957,3,0) ∨ k = (256,7966,0,0) ∨ k = (256,7966,1,0) ∨ k = (256,7966,2,0) ∨ k = (256,7966,3,0) ∨ k = (256,7966,4,0) ∨ k = (256,7971,0,0) ∨ k = (256,7971,1,0) ∨ k = (256,7971,2,0) ∨ k = (256,7971,3,0) ∨ k = (256,7971,4,0) ∨ k = (256,7987,3,0) ∨ k = (256,7989,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L7957S0O0.box = b := Option.some.inj (sourceP256L7957S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0016.rowP256L7957S0O0 p w inside
  · subst k
    have same : P256L7957S1O0.box = b := Option.some.inj (sourceP256L7957S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0016.rowP256L7957S1O0 p w inside
  · subst k
    have same : P256L7957S2O0.box = b := Option.some.inj (sourceP256L7957S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0016.rowP256L7957S2O0 p w inside
  · subst k
    have same : P256L7957S3O0.box = b := Option.some.inj (sourceP256L7957S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0016.rowP256L7957S3O0 p w inside
  · subst k
    have same : P256L7966S0O0.box = b := Option.some.inj (sourceP256L7966S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0016.rowP256L7966S0O0 p w inside
  · subst k
    have same : P256L7966S1O0.box = b := Option.some.inj (sourceP256L7966S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0016.rowP256L7966S1O0 p w inside
  · subst k
    have same : P256L7966S2O0.box = b := Option.some.inj (sourceP256L7966S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0016.rowP256L7966S2O0 p w inside
  · subst k
    have same : P256L7966S3O0.box = b := Option.some.inj (sourceP256L7966S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0016.rowP256L7966S3O0 p w inside
  · subst k
    have same : P256L7966S4O0.box = b := Option.some.inj (sourceP256L7966S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0016.rowP256L7966S4O0 p w inside
  · subst k
    have same : P256L7971S0O0.box = b := Option.some.inj (sourceP256L7971S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0016.rowP256L7971S0O0 p w inside
  · subst k
    have same : P256L7971S1O0.box = b := Option.some.inj (sourceP256L7971S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0016.rowP256L7971S1O0 p w inside
  · subst k
    have same : P256L7971S2O0.box = b := Option.some.inj (sourceP256L7971S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0016.rowP256L7971S2O0 p w inside
  · subst k
    have same : P256L7971S3O0.box = b := Option.some.inj (sourceP256L7971S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0016.rowP256L7971S3O0 p w inside
  · subst k
    have same : P256L7971S4O0.box = b := Option.some.inj (sourceP256L7971S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0016.rowP256L7971S4O0 p w inside
  · subst k
    have same : P256L7987S3O0.box = b := Option.some.inj (sourceP256L7987S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0016.rowP256L7987S3O0 p w inside
  · subst k
    have same : P256L7989S0O0.box = b := Option.some.inj (sourceP256L7989S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0016.rowP256L7989S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0016
