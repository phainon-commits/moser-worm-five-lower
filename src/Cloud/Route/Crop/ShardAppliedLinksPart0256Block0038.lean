import Cloud.Route.Crop.AppliedLinksPart0256Block0038
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0038
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,12733,2,0),P256L12733S2O0.box),((256,12733,3,0),P256L12733S3O0.box),((256,12733,4,0),P256L12733S4O0.box),((256,12733,5,0),P256L12733S5O0.box),((256,12733,6,0),P256L12733S6O0.box),((256,12733,7,0),P256L12733S7O0.box),((256,12733,8,0),P256L12733S8O0.box),((256,12733,9,0),P256L12733S9O0.box),((256,12753,0,0),P256L12753S0O0.box),((256,12753,1,0),P256L12753S1O0.box),((256,12753,2,0),P256L12753S2O0.box),((256,12753,3,0),P256L12753S3O0.box),((256,12753,4,0),P256L12753S4O0.box),((256,12762,0,0),P256L12762S0O0.box),((256,12767,0,0),P256L12767S0O0.box),((256,12767,1,0),P256L12767S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L12733S2O0 : source (256,12733,2,0) = some P256L12733S2O0.box := by decide +kernel
theorem sourceP256L12733S3O0 : source (256,12733,3,0) = some P256L12733S3O0.box := by decide +kernel
theorem sourceP256L12733S4O0 : source (256,12733,4,0) = some P256L12733S4O0.box := by decide +kernel
theorem sourceP256L12733S5O0 : source (256,12733,5,0) = some P256L12733S5O0.box := by decide +kernel
theorem sourceP256L12733S6O0 : source (256,12733,6,0) = some P256L12733S6O0.box := by decide +kernel
theorem sourceP256L12733S7O0 : source (256,12733,7,0) = some P256L12733S7O0.box := by decide +kernel
theorem sourceP256L12733S8O0 : source (256,12733,8,0) = some P256L12733S8O0.box := by decide +kernel
theorem sourceP256L12733S9O0 : source (256,12733,9,0) = some P256L12733S9O0.box := by decide +kernel
theorem sourceP256L12753S0O0 : source (256,12753,0,0) = some P256L12753S0O0.box := by decide +kernel
theorem sourceP256L12753S1O0 : source (256,12753,1,0) = some P256L12753S1O0.box := by decide +kernel
theorem sourceP256L12753S2O0 : source (256,12753,2,0) = some P256L12753S2O0.box := by decide +kernel
theorem sourceP256L12753S3O0 : source (256,12753,3,0) = some P256L12753S3O0.box := by decide +kernel
theorem sourceP256L12753S4O0 : source (256,12753,4,0) = some P256L12753S4O0.box := by decide +kernel
theorem sourceP256L12762S0O0 : source (256,12762,0,0) = some P256L12762S0O0.box := by decide +kernel
theorem sourceP256L12767S0O0 : source (256,12767,0,0) = some P256L12767S0O0.box := by decide +kernel
theorem sourceP256L12767S1O0 : source (256,12767,1,0) = some P256L12767S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,12733,2,0) ∨ k = (256,12733,3,0) ∨ k = (256,12733,4,0) ∨ k = (256,12733,5,0) ∨ k = (256,12733,6,0) ∨ k = (256,12733,7,0) ∨ k = (256,12733,8,0) ∨ k = (256,12733,9,0) ∨ k = (256,12753,0,0) ∨ k = (256,12753,1,0) ∨ k = (256,12753,2,0) ∨ k = (256,12753,3,0) ∨ k = (256,12753,4,0) ∨ k = (256,12762,0,0) ∨ k = (256,12767,0,0) ∨ k = (256,12767,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L12733S2O0.box = b := Option.some.inj (sourceP256L12733S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0038.rowP256L12733S2O0 p w inside
  · subst k
    have same : P256L12733S3O0.box = b := Option.some.inj (sourceP256L12733S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0038.rowP256L12733S3O0 p w inside
  · subst k
    have same : P256L12733S4O0.box = b := Option.some.inj (sourceP256L12733S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0038.rowP256L12733S4O0 p w inside
  · subst k
    have same : P256L12733S5O0.box = b := Option.some.inj (sourceP256L12733S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0038.rowP256L12733S5O0 p w inside
  · subst k
    have same : P256L12733S6O0.box = b := Option.some.inj (sourceP256L12733S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0038.rowP256L12733S6O0 p w inside
  · subst k
    have same : P256L12733S7O0.box = b := Option.some.inj (sourceP256L12733S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0038.rowP256L12733S7O0 p w inside
  · subst k
    have same : P256L12733S8O0.box = b := Option.some.inj (sourceP256L12733S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0038.rowP256L12733S8O0 p w inside
  · subst k
    have same : P256L12733S9O0.box = b := Option.some.inj (sourceP256L12733S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0038.rowP256L12733S9O0 p w inside
  · subst k
    have same : P256L12753S0O0.box = b := Option.some.inj (sourceP256L12753S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0038.rowP256L12753S0O0 p w inside
  · subst k
    have same : P256L12753S1O0.box = b := Option.some.inj (sourceP256L12753S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0038.rowP256L12753S1O0 p w inside
  · subst k
    have same : P256L12753S2O0.box = b := Option.some.inj (sourceP256L12753S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0038.rowP256L12753S2O0 p w inside
  · subst k
    have same : P256L12753S3O0.box = b := Option.some.inj (sourceP256L12753S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0038.rowP256L12753S3O0 p w inside
  · subst k
    have same : P256L12753S4O0.box = b := Option.some.inj (sourceP256L12753S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0038.rowP256L12753S4O0 p w inside
  · subst k
    have same : P256L12762S0O0.box = b := Option.some.inj (sourceP256L12762S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0038.rowP256L12762S0O0 p w inside
  · subst k
    have same : P256L12767S0O0.box = b := Option.some.inj (sourceP256L12767S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0038.rowP256L12767S0O0 p w inside
  · subst k
    have same : P256L12767S1O0.box = b := Option.some.inj (sourceP256L12767S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0038.rowP256L12767S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0038
