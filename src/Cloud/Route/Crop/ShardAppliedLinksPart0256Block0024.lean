import Cloud.Route.Crop.AppliedLinksPart0256Block0024
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0024
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,9066,0,0),P256L9066S0O0.box),((256,9066,1,0),P256L9066S1O0.box),((256,9066,2,0),P256L9066S2O0.box),((256,9066,3,0),P256L9066S3O0.box),((256,9104,0,0),P256L9104S0O0.box),((256,9104,1,0),P256L9104S1O0.box),((256,9123,0,0),P256L9123S0O0.box),((256,9123,3,0),P256L9123S3O0.box),((256,9123,4,0),P256L9123S4O0.box),((256,9123,5,0),P256L9123S5O0.box),((256,9123,6,0),P256L9123S6O0.box),((256,9126,0,0),P256L9126S0O0.box),((256,9126,1,0),P256L9126S1O0.box),((256,9128,0,0),P256L9128S0O0.box),((256,9128,2,0),P256L9128S2O0.box),((256,9137,0,0),P256L9137S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L9066S0O0 : source (256,9066,0,0) = some P256L9066S0O0.box := by decide +kernel
theorem sourceP256L9066S1O0 : source (256,9066,1,0) = some P256L9066S1O0.box := by decide +kernel
theorem sourceP256L9066S2O0 : source (256,9066,2,0) = some P256L9066S2O0.box := by decide +kernel
theorem sourceP256L9066S3O0 : source (256,9066,3,0) = some P256L9066S3O0.box := by decide +kernel
theorem sourceP256L9104S0O0 : source (256,9104,0,0) = some P256L9104S0O0.box := by decide +kernel
theorem sourceP256L9104S1O0 : source (256,9104,1,0) = some P256L9104S1O0.box := by decide +kernel
theorem sourceP256L9123S0O0 : source (256,9123,0,0) = some P256L9123S0O0.box := by decide +kernel
theorem sourceP256L9123S3O0 : source (256,9123,3,0) = some P256L9123S3O0.box := by decide +kernel
theorem sourceP256L9123S4O0 : source (256,9123,4,0) = some P256L9123S4O0.box := by decide +kernel
theorem sourceP256L9123S5O0 : source (256,9123,5,0) = some P256L9123S5O0.box := by decide +kernel
theorem sourceP256L9123S6O0 : source (256,9123,6,0) = some P256L9123S6O0.box := by decide +kernel
theorem sourceP256L9126S0O0 : source (256,9126,0,0) = some P256L9126S0O0.box := by decide +kernel
theorem sourceP256L9126S1O0 : source (256,9126,1,0) = some P256L9126S1O0.box := by decide +kernel
theorem sourceP256L9128S0O0 : source (256,9128,0,0) = some P256L9128S0O0.box := by decide +kernel
theorem sourceP256L9128S2O0 : source (256,9128,2,0) = some P256L9128S2O0.box := by decide +kernel
theorem sourceP256L9137S0O0 : source (256,9137,0,0) = some P256L9137S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,9066,0,0) ∨ k = (256,9066,1,0) ∨ k = (256,9066,2,0) ∨ k = (256,9066,3,0) ∨ k = (256,9104,0,0) ∨ k = (256,9104,1,0) ∨ k = (256,9123,0,0) ∨ k = (256,9123,3,0) ∨ k = (256,9123,4,0) ∨ k = (256,9123,5,0) ∨ k = (256,9123,6,0) ∨ k = (256,9126,0,0) ∨ k = (256,9126,1,0) ∨ k = (256,9128,0,0) ∨ k = (256,9128,2,0) ∨ k = (256,9137,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L9066S0O0.box = b := Option.some.inj (sourceP256L9066S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0024.rowP256L9066S0O0 p w inside
  · subst k
    have same : P256L9066S1O0.box = b := Option.some.inj (sourceP256L9066S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0024.rowP256L9066S1O0 p w inside
  · subst k
    have same : P256L9066S2O0.box = b := Option.some.inj (sourceP256L9066S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0024.rowP256L9066S2O0 p w inside
  · subst k
    have same : P256L9066S3O0.box = b := Option.some.inj (sourceP256L9066S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0024.rowP256L9066S3O0 p w inside
  · subst k
    have same : P256L9104S0O0.box = b := Option.some.inj (sourceP256L9104S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0024.rowP256L9104S0O0 p w inside
  · subst k
    have same : P256L9104S1O0.box = b := Option.some.inj (sourceP256L9104S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0024.rowP256L9104S1O0 p w inside
  · subst k
    have same : P256L9123S0O0.box = b := Option.some.inj (sourceP256L9123S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0024.rowP256L9123S0O0 p w inside
  · subst k
    have same : P256L9123S3O0.box = b := Option.some.inj (sourceP256L9123S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0024.rowP256L9123S3O0 p w inside
  · subst k
    have same : P256L9123S4O0.box = b := Option.some.inj (sourceP256L9123S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0024.rowP256L9123S4O0 p w inside
  · subst k
    have same : P256L9123S5O0.box = b := Option.some.inj (sourceP256L9123S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0024.rowP256L9123S5O0 p w inside
  · subst k
    have same : P256L9123S6O0.box = b := Option.some.inj (sourceP256L9123S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0024.rowP256L9123S6O0 p w inside
  · subst k
    have same : P256L9126S0O0.box = b := Option.some.inj (sourceP256L9126S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0024.rowP256L9126S0O0 p w inside
  · subst k
    have same : P256L9126S1O0.box = b := Option.some.inj (sourceP256L9126S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0024.rowP256L9126S1O0 p w inside
  · subst k
    have same : P256L9128S0O0.box = b := Option.some.inj (sourceP256L9128S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0024.rowP256L9128S0O0 p w inside
  · subst k
    have same : P256L9128S2O0.box = b := Option.some.inj (sourceP256L9128S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0024.rowP256L9128S2O0 p w inside
  · subst k
    have same : P256L9137S0O0.box = b := Option.some.inj (sourceP256L9137S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0024.rowP256L9137S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0024
