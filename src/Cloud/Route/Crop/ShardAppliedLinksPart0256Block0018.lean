import Cloud.Route.Crop.AppliedLinksPart0256Block0018
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0018
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,8621,4,0),P256L8621S4O0.box),((256,8621,5,0),P256L8621S5O0.box),((256,8621,7,0),P256L8621S7O0.box),((256,8688,0,0),P256L8688S0O0.box),((256,8702,0,0),P256L8702S0O0.box),((256,8715,0,0),P256L8715S0O0.box),((256,8715,5,0),P256L8715S5O0.box),((256,8829,0,0),P256L8829S0O0.box),((256,8865,3,0),P256L8865S3O0.box),((256,8951,0,0),P256L8951S0O0.box),((256,8951,1,0),P256L8951S1O0.box),((256,8951,2,0),P256L8951S2O0.box),((256,8951,3,0),P256L8951S3O0.box),((256,8951,7,0),P256L8951S7O0.box),((256,8951,8,0),P256L8951S8O0.box),((256,8951,9,0),P256L8951S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L8621S4O0 : source (256,8621,4,0) = some P256L8621S4O0.box := by decide +kernel
theorem sourceP256L8621S5O0 : source (256,8621,5,0) = some P256L8621S5O0.box := by decide +kernel
theorem sourceP256L8621S7O0 : source (256,8621,7,0) = some P256L8621S7O0.box := by decide +kernel
theorem sourceP256L8688S0O0 : source (256,8688,0,0) = some P256L8688S0O0.box := by decide +kernel
theorem sourceP256L8702S0O0 : source (256,8702,0,0) = some P256L8702S0O0.box := by decide +kernel
theorem sourceP256L8715S0O0 : source (256,8715,0,0) = some P256L8715S0O0.box := by decide +kernel
theorem sourceP256L8715S5O0 : source (256,8715,5,0) = some P256L8715S5O0.box := by decide +kernel
theorem sourceP256L8829S0O0 : source (256,8829,0,0) = some P256L8829S0O0.box := by decide +kernel
theorem sourceP256L8865S3O0 : source (256,8865,3,0) = some P256L8865S3O0.box := by decide +kernel
theorem sourceP256L8951S0O0 : source (256,8951,0,0) = some P256L8951S0O0.box := by decide +kernel
theorem sourceP256L8951S1O0 : source (256,8951,1,0) = some P256L8951S1O0.box := by decide +kernel
theorem sourceP256L8951S2O0 : source (256,8951,2,0) = some P256L8951S2O0.box := by decide +kernel
theorem sourceP256L8951S3O0 : source (256,8951,3,0) = some P256L8951S3O0.box := by decide +kernel
theorem sourceP256L8951S7O0 : source (256,8951,7,0) = some P256L8951S7O0.box := by decide +kernel
theorem sourceP256L8951S8O0 : source (256,8951,8,0) = some P256L8951S8O0.box := by decide +kernel
theorem sourceP256L8951S9O0 : source (256,8951,9,0) = some P256L8951S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,8621,4,0) ∨ k = (256,8621,5,0) ∨ k = (256,8621,7,0) ∨ k = (256,8688,0,0) ∨ k = (256,8702,0,0) ∨ k = (256,8715,0,0) ∨ k = (256,8715,5,0) ∨ k = (256,8829,0,0) ∨ k = (256,8865,3,0) ∨ k = (256,8951,0,0) ∨ k = (256,8951,1,0) ∨ k = (256,8951,2,0) ∨ k = (256,8951,3,0) ∨ k = (256,8951,7,0) ∨ k = (256,8951,8,0) ∨ k = (256,8951,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L8621S4O0.box = b := Option.some.inj (sourceP256L8621S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0018.rowP256L8621S4O0 p w inside
  · subst k
    have same : P256L8621S5O0.box = b := Option.some.inj (sourceP256L8621S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0018.rowP256L8621S5O0 p w inside
  · subst k
    have same : P256L8621S7O0.box = b := Option.some.inj (sourceP256L8621S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0018.rowP256L8621S7O0 p w inside
  · subst k
    have same : P256L8688S0O0.box = b := Option.some.inj (sourceP256L8688S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0018.rowP256L8688S0O0 p w inside
  · subst k
    have same : P256L8702S0O0.box = b := Option.some.inj (sourceP256L8702S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0018.rowP256L8702S0O0 p w inside
  · subst k
    have same : P256L8715S0O0.box = b := Option.some.inj (sourceP256L8715S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0018.rowP256L8715S0O0 p w inside
  · subst k
    have same : P256L8715S5O0.box = b := Option.some.inj (sourceP256L8715S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0018.rowP256L8715S5O0 p w inside
  · subst k
    have same : P256L8829S0O0.box = b := Option.some.inj (sourceP256L8829S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0018.rowP256L8829S0O0 p w inside
  · subst k
    have same : P256L8865S3O0.box = b := Option.some.inj (sourceP256L8865S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0018.rowP256L8865S3O0 p w inside
  · subst k
    have same : P256L8951S0O0.box = b := Option.some.inj (sourceP256L8951S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0018.rowP256L8951S0O0 p w inside
  · subst k
    have same : P256L8951S1O0.box = b := Option.some.inj (sourceP256L8951S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0018.rowP256L8951S1O0 p w inside
  · subst k
    have same : P256L8951S2O0.box = b := Option.some.inj (sourceP256L8951S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0018.rowP256L8951S2O0 p w inside
  · subst k
    have same : P256L8951S3O0.box = b := Option.some.inj (sourceP256L8951S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0018.rowP256L8951S3O0 p w inside
  · subst k
    have same : P256L8951S7O0.box = b := Option.some.inj (sourceP256L8951S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0018.rowP256L8951S7O0 p w inside
  · subst k
    have same : P256L8951S8O0.box = b := Option.some.inj (sourceP256L8951S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0018.rowP256L8951S8O0 p w inside
  · subst k
    have same : P256L8951S9O0.box = b := Option.some.inj (sourceP256L8951S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0018.rowP256L8951S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0018
