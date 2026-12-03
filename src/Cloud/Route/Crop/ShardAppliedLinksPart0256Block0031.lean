import Cloud.Route.Crop.AppliedLinksPart0256Block0031
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0031
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,10280,4,0),P256L10280S4O0.box),((256,10280,5,0),P256L10280S5O0.box),((256,10280,6,0),P256L10280S6O0.box),((256,10280,7,0),P256L10280S7O0.box),((256,10280,8,0),P256L10280S8O0.box),((256,10280,9,0),P256L10280S9O0.box),((256,10280,10,0),P256L10280S10O0.box),((256,10280,11,0),P256L10280S11O0.box),((256,10280,12,0),P256L10280S12O0.box),((256,10288,0,0),P256L10288S0O0.box),((256,10288,1,0),P256L10288S1O0.box),((256,10288,2,0),P256L10288S2O0.box),((256,10288,3,0),P256L10288S3O0.box),((256,10288,4,0),P256L10288S4O0.box),((256,10288,5,0),P256L10288S5O0.box),((256,10302,0,0),P256L10302S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L10280S4O0 : source (256,10280,4,0) = some P256L10280S4O0.box := by decide +kernel
theorem sourceP256L10280S5O0 : source (256,10280,5,0) = some P256L10280S5O0.box := by decide +kernel
theorem sourceP256L10280S6O0 : source (256,10280,6,0) = some P256L10280S6O0.box := by decide +kernel
theorem sourceP256L10280S7O0 : source (256,10280,7,0) = some P256L10280S7O0.box := by decide +kernel
theorem sourceP256L10280S8O0 : source (256,10280,8,0) = some P256L10280S8O0.box := by decide +kernel
theorem sourceP256L10280S9O0 : source (256,10280,9,0) = some P256L10280S9O0.box := by decide +kernel
theorem sourceP256L10280S10O0 : source (256,10280,10,0) = some P256L10280S10O0.box := by decide +kernel
theorem sourceP256L10280S11O0 : source (256,10280,11,0) = some P256L10280S11O0.box := by decide +kernel
theorem sourceP256L10280S12O0 : source (256,10280,12,0) = some P256L10280S12O0.box := by decide +kernel
theorem sourceP256L10288S0O0 : source (256,10288,0,0) = some P256L10288S0O0.box := by decide +kernel
theorem sourceP256L10288S1O0 : source (256,10288,1,0) = some P256L10288S1O0.box := by decide +kernel
theorem sourceP256L10288S2O0 : source (256,10288,2,0) = some P256L10288S2O0.box := by decide +kernel
theorem sourceP256L10288S3O0 : source (256,10288,3,0) = some P256L10288S3O0.box := by decide +kernel
theorem sourceP256L10288S4O0 : source (256,10288,4,0) = some P256L10288S4O0.box := by decide +kernel
theorem sourceP256L10288S5O0 : source (256,10288,5,0) = some P256L10288S5O0.box := by decide +kernel
theorem sourceP256L10302S0O0 : source (256,10302,0,0) = some P256L10302S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,10280,4,0) ∨ k = (256,10280,5,0) ∨ k = (256,10280,6,0) ∨ k = (256,10280,7,0) ∨ k = (256,10280,8,0) ∨ k = (256,10280,9,0) ∨ k = (256,10280,10,0) ∨ k = (256,10280,11,0) ∨ k = (256,10280,12,0) ∨ k = (256,10288,0,0) ∨ k = (256,10288,1,0) ∨ k = (256,10288,2,0) ∨ k = (256,10288,3,0) ∨ k = (256,10288,4,0) ∨ k = (256,10288,5,0) ∨ k = (256,10302,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L10280S4O0.box = b := Option.some.inj (sourceP256L10280S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0031.rowP256L10280S4O0 p w inside
  · subst k
    have same : P256L10280S5O0.box = b := Option.some.inj (sourceP256L10280S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0031.rowP256L10280S5O0 p w inside
  · subst k
    have same : P256L10280S6O0.box = b := Option.some.inj (sourceP256L10280S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0031.rowP256L10280S6O0 p w inside
  · subst k
    have same : P256L10280S7O0.box = b := Option.some.inj (sourceP256L10280S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0031.rowP256L10280S7O0 p w inside
  · subst k
    have same : P256L10280S8O0.box = b := Option.some.inj (sourceP256L10280S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0031.rowP256L10280S8O0 p w inside
  · subst k
    have same : P256L10280S9O0.box = b := Option.some.inj (sourceP256L10280S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0031.rowP256L10280S9O0 p w inside
  · subst k
    have same : P256L10280S10O0.box = b := Option.some.inj (sourceP256L10280S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0031.rowP256L10280S10O0 p w inside
  · subst k
    have same : P256L10280S11O0.box = b := Option.some.inj (sourceP256L10280S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0031.rowP256L10280S11O0 p w inside
  · subst k
    have same : P256L10280S12O0.box = b := Option.some.inj (sourceP256L10280S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0031.rowP256L10280S12O0 p w inside
  · subst k
    have same : P256L10288S0O0.box = b := Option.some.inj (sourceP256L10288S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0031.rowP256L10288S0O0 p w inside
  · subst k
    have same : P256L10288S1O0.box = b := Option.some.inj (sourceP256L10288S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0031.rowP256L10288S1O0 p w inside
  · subst k
    have same : P256L10288S2O0.box = b := Option.some.inj (sourceP256L10288S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0031.rowP256L10288S2O0 p w inside
  · subst k
    have same : P256L10288S3O0.box = b := Option.some.inj (sourceP256L10288S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0031.rowP256L10288S3O0 p w inside
  · subst k
    have same : P256L10288S4O0.box = b := Option.some.inj (sourceP256L10288S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0031.rowP256L10288S4O0 p w inside
  · subst k
    have same : P256L10288S5O0.box = b := Option.some.inj (sourceP256L10288S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0031.rowP256L10288S5O0 p w inside
  · subst k
    have same : P256L10302S0O0.box = b := Option.some.inj (sourceP256L10302S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0031.rowP256L10302S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0031
