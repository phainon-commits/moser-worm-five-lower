import Cloud.Route.Crop.AppliedLinksPart0256Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,4671,0,0),P256L4671S0O0.box),((256,4671,3,0),P256L4671S3O0.box),((256,4677,0,0),P256L4677S0O0.box),((256,4677,1,0),P256L4677S1O0.box),((256,4677,2,0),P256L4677S2O0.box),((256,4677,3,0),P256L4677S3O0.box),((256,4677,4,0),P256L4677S4O0.box),((256,4677,5,0),P256L4677S5O0.box),((256,4677,6,0),P256L4677S6O0.box),((256,4677,7,0),P256L4677S7O0.box),((256,4684,0,0),P256L4684S0O0.box),((256,4684,2,0),P256L4684S2O0.box),((256,4684,3,0),P256L4684S3O0.box),((256,4684,4,0),P256L4684S4O0.box),((256,4684,5,0),P256L4684S5O0.box),((256,4684,6,0),P256L4684S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L4671S0O0 : source (256,4671,0,0) = some P256L4671S0O0.box := by decide +kernel
theorem sourceP256L4671S3O0 : source (256,4671,3,0) = some P256L4671S3O0.box := by decide +kernel
theorem sourceP256L4677S0O0 : source (256,4677,0,0) = some P256L4677S0O0.box := by decide +kernel
theorem sourceP256L4677S1O0 : source (256,4677,1,0) = some P256L4677S1O0.box := by decide +kernel
theorem sourceP256L4677S2O0 : source (256,4677,2,0) = some P256L4677S2O0.box := by decide +kernel
theorem sourceP256L4677S3O0 : source (256,4677,3,0) = some P256L4677S3O0.box := by decide +kernel
theorem sourceP256L4677S4O0 : source (256,4677,4,0) = some P256L4677S4O0.box := by decide +kernel
theorem sourceP256L4677S5O0 : source (256,4677,5,0) = some P256L4677S5O0.box := by decide +kernel
theorem sourceP256L4677S6O0 : source (256,4677,6,0) = some P256L4677S6O0.box := by decide +kernel
theorem sourceP256L4677S7O0 : source (256,4677,7,0) = some P256L4677S7O0.box := by decide +kernel
theorem sourceP256L4684S0O0 : source (256,4684,0,0) = some P256L4684S0O0.box := by decide +kernel
theorem sourceP256L4684S2O0 : source (256,4684,2,0) = some P256L4684S2O0.box := by decide +kernel
theorem sourceP256L4684S3O0 : source (256,4684,3,0) = some P256L4684S3O0.box := by decide +kernel
theorem sourceP256L4684S4O0 : source (256,4684,4,0) = some P256L4684S4O0.box := by decide +kernel
theorem sourceP256L4684S5O0 : source (256,4684,5,0) = some P256L4684S5O0.box := by decide +kernel
theorem sourceP256L4684S6O0 : source (256,4684,6,0) = some P256L4684S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,4671,0,0) ∨ k = (256,4671,3,0) ∨ k = (256,4677,0,0) ∨ k = (256,4677,1,0) ∨ k = (256,4677,2,0) ∨ k = (256,4677,3,0) ∨ k = (256,4677,4,0) ∨ k = (256,4677,5,0) ∨ k = (256,4677,6,0) ∨ k = (256,4677,7,0) ∨ k = (256,4684,0,0) ∨ k = (256,4684,2,0) ∨ k = (256,4684,3,0) ∨ k = (256,4684,4,0) ∨ k = (256,4684,5,0) ∨ k = (256,4684,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L4671S0O0.box = b := Option.some.inj (sourceP256L4671S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0002.rowP256L4671S0O0 p w inside
  · subst k
    have same : P256L4671S3O0.box = b := Option.some.inj (sourceP256L4671S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0002.rowP256L4671S3O0 p w inside
  · subst k
    have same : P256L4677S0O0.box = b := Option.some.inj (sourceP256L4677S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0002.rowP256L4677S0O0 p w inside
  · subst k
    have same : P256L4677S1O0.box = b := Option.some.inj (sourceP256L4677S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0002.rowP256L4677S1O0 p w inside
  · subst k
    have same : P256L4677S2O0.box = b := Option.some.inj (sourceP256L4677S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0002.rowP256L4677S2O0 p w inside
  · subst k
    have same : P256L4677S3O0.box = b := Option.some.inj (sourceP256L4677S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0002.rowP256L4677S3O0 p w inside
  · subst k
    have same : P256L4677S4O0.box = b := Option.some.inj (sourceP256L4677S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0002.rowP256L4677S4O0 p w inside
  · subst k
    have same : P256L4677S5O0.box = b := Option.some.inj (sourceP256L4677S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0002.rowP256L4677S5O0 p w inside
  · subst k
    have same : P256L4677S6O0.box = b := Option.some.inj (sourceP256L4677S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0002.rowP256L4677S6O0 p w inside
  · subst k
    have same : P256L4677S7O0.box = b := Option.some.inj (sourceP256L4677S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0002.rowP256L4677S7O0 p w inside
  · subst k
    have same : P256L4684S0O0.box = b := Option.some.inj (sourceP256L4684S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0002.rowP256L4684S0O0 p w inside
  · subst k
    have same : P256L4684S2O0.box = b := Option.some.inj (sourceP256L4684S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0002.rowP256L4684S2O0 p w inside
  · subst k
    have same : P256L4684S3O0.box = b := Option.some.inj (sourceP256L4684S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0002.rowP256L4684S3O0 p w inside
  · subst k
    have same : P256L4684S4O0.box = b := Option.some.inj (sourceP256L4684S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0002.rowP256L4684S4O0 p w inside
  · subst k
    have same : P256L4684S5O0.box = b := Option.some.inj (sourceP256L4684S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0002.rowP256L4684S5O0 p w inside
  · subst k
    have same : P256L4684S6O0.box = b := Option.some.inj (sourceP256L4684S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0002.rowP256L4684S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0002
