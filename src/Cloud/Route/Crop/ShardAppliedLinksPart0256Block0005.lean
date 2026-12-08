import Cloud.Route.Crop.AppliedLinksPart0256Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,5465,14,0),P256L5465S14O0.box),((256,5473,0,0),P256L5473S0O0.box),((256,5473,1,0),P256L5473S1O0.box),((256,5473,2,0),P256L5473S2O0.box),((256,5586,0,0),P256L5586S0O0.box),((256,5586,1,0),P256L5586S1O0.box),((256,5586,2,0),P256L5586S2O0.box),((256,5586,3,0),P256L5586S3O0.box),((256,5613,3,0),P256L5613S3O0.box),((256,5613,5,0),P256L5613S5O0.box),((256,5614,0,0),P256L5614S0O0.box),((256,5614,2,0),P256L5614S2O0.box),((256,5635,0,0),P256L5635S0O0.box),((256,5635,1,0),P256L5635S1O0.box),((256,5635,2,0),P256L5635S2O0.box),((256,5635,3,0),P256L5635S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L5465S14O0 : source (256,5465,14,0) = some P256L5465S14O0.box := by decide +kernel
theorem sourceP256L5473S0O0 : source (256,5473,0,0) = some P256L5473S0O0.box := by decide +kernel
theorem sourceP256L5473S1O0 : source (256,5473,1,0) = some P256L5473S1O0.box := by decide +kernel
theorem sourceP256L5473S2O0 : source (256,5473,2,0) = some P256L5473S2O0.box := by decide +kernel
theorem sourceP256L5586S0O0 : source (256,5586,0,0) = some P256L5586S0O0.box := by decide +kernel
theorem sourceP256L5586S1O0 : source (256,5586,1,0) = some P256L5586S1O0.box := by decide +kernel
theorem sourceP256L5586S2O0 : source (256,5586,2,0) = some P256L5586S2O0.box := by decide +kernel
theorem sourceP256L5586S3O0 : source (256,5586,3,0) = some P256L5586S3O0.box := by decide +kernel
theorem sourceP256L5613S3O0 : source (256,5613,3,0) = some P256L5613S3O0.box := by decide +kernel
theorem sourceP256L5613S5O0 : source (256,5613,5,0) = some P256L5613S5O0.box := by decide +kernel
theorem sourceP256L5614S0O0 : source (256,5614,0,0) = some P256L5614S0O0.box := by decide +kernel
theorem sourceP256L5614S2O0 : source (256,5614,2,0) = some P256L5614S2O0.box := by decide +kernel
theorem sourceP256L5635S0O0 : source (256,5635,0,0) = some P256L5635S0O0.box := by decide +kernel
theorem sourceP256L5635S1O0 : source (256,5635,1,0) = some P256L5635S1O0.box := by decide +kernel
theorem sourceP256L5635S2O0 : source (256,5635,2,0) = some P256L5635S2O0.box := by decide +kernel
theorem sourceP256L5635S3O0 : source (256,5635,3,0) = some P256L5635S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,5465,14,0) ∨ k = (256,5473,0,0) ∨ k = (256,5473,1,0) ∨ k = (256,5473,2,0) ∨ k = (256,5586,0,0) ∨ k = (256,5586,1,0) ∨ k = (256,5586,2,0) ∨ k = (256,5586,3,0) ∨ k = (256,5613,3,0) ∨ k = (256,5613,5,0) ∨ k = (256,5614,0,0) ∨ k = (256,5614,2,0) ∨ k = (256,5635,0,0) ∨ k = (256,5635,1,0) ∨ k = (256,5635,2,0) ∨ k = (256,5635,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L5465S14O0.box = b := Option.some.inj (sourceP256L5465S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0005.rowP256L5465S14O0 p w inside
  · subst k
    have same : P256L5473S0O0.box = b := Option.some.inj (sourceP256L5473S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0005.rowP256L5473S0O0 p w inside
  · subst k
    have same : P256L5473S1O0.box = b := Option.some.inj (sourceP256L5473S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0005.rowP256L5473S1O0 p w inside
  · subst k
    have same : P256L5473S2O0.box = b := Option.some.inj (sourceP256L5473S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0005.rowP256L5473S2O0 p w inside
  · subst k
    have same : P256L5586S0O0.box = b := Option.some.inj (sourceP256L5586S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0005.rowP256L5586S0O0 p w inside
  · subst k
    have same : P256L5586S1O0.box = b := Option.some.inj (sourceP256L5586S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0005.rowP256L5586S1O0 p w inside
  · subst k
    have same : P256L5586S2O0.box = b := Option.some.inj (sourceP256L5586S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0005.rowP256L5586S2O0 p w inside
  · subst k
    have same : P256L5586S3O0.box = b := Option.some.inj (sourceP256L5586S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0005.rowP256L5586S3O0 p w inside
  · subst k
    have same : P256L5613S3O0.box = b := Option.some.inj (sourceP256L5613S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0005.rowP256L5613S3O0 p w inside
  · subst k
    have same : P256L5613S5O0.box = b := Option.some.inj (sourceP256L5613S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0005.rowP256L5613S5O0 p w inside
  · subst k
    have same : P256L5614S0O0.box = b := Option.some.inj (sourceP256L5614S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0005.rowP256L5614S0O0 p w inside
  · subst k
    have same : P256L5614S2O0.box = b := Option.some.inj (sourceP256L5614S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0005.rowP256L5614S2O0 p w inside
  · subst k
    have same : P256L5635S0O0.box = b := Option.some.inj (sourceP256L5635S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0005.rowP256L5635S0O0 p w inside
  · subst k
    have same : P256L5635S1O0.box = b := Option.some.inj (sourceP256L5635S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0005.rowP256L5635S1O0 p w inside
  · subst k
    have same : P256L5635S2O0.box = b := Option.some.inj (sourceP256L5635S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0005.rowP256L5635S2O0 p w inside
  · subst k
    have same : P256L5635S3O0.box = b := Option.some.inj (sourceP256L5635S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0005.rowP256L5635S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0005
