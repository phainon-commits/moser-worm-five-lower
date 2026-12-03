import Cloud.Route.Crop.AppliedLinksPart0256Block0033
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0033
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,10364,1,0),P256L10364S1O0.box),((256,10388,0,0),P256L10388S0O0.box),((256,10388,1,0),P256L10388S1O0.box),((256,10388,2,0),P256L10388S2O0.box),((256,10388,5,0),P256L10388S5O0.box),((256,10388,6,0),P256L10388S6O0.box),((256,10388,8,0),P256L10388S8O0.box),((256,10388,9,0),P256L10388S9O0.box),((256,10388,10,0),P256L10388S10O0.box),((256,10589,1,0),P256L10589S1O0.box),((256,10589,5,0),P256L10589S5O0.box),((256,10589,6,0),P256L10589S6O0.box),((256,10589,7,0),P256L10589S7O0.box),((256,11453,2,0),P256L11453S2O0.box),((256,11453,3,0),P256L11453S3O0.box),((256,11453,5,0),P256L11453S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L10364S1O0 : source (256,10364,1,0) = some P256L10364S1O0.box := by decide +kernel
theorem sourceP256L10388S0O0 : source (256,10388,0,0) = some P256L10388S0O0.box := by decide +kernel
theorem sourceP256L10388S1O0 : source (256,10388,1,0) = some P256L10388S1O0.box := by decide +kernel
theorem sourceP256L10388S2O0 : source (256,10388,2,0) = some P256L10388S2O0.box := by decide +kernel
theorem sourceP256L10388S5O0 : source (256,10388,5,0) = some P256L10388S5O0.box := by decide +kernel
theorem sourceP256L10388S6O0 : source (256,10388,6,0) = some P256L10388S6O0.box := by decide +kernel
theorem sourceP256L10388S8O0 : source (256,10388,8,0) = some P256L10388S8O0.box := by decide +kernel
theorem sourceP256L10388S9O0 : source (256,10388,9,0) = some P256L10388S9O0.box := by decide +kernel
theorem sourceP256L10388S10O0 : source (256,10388,10,0) = some P256L10388S10O0.box := by decide +kernel
theorem sourceP256L10589S1O0 : source (256,10589,1,0) = some P256L10589S1O0.box := by decide +kernel
theorem sourceP256L10589S5O0 : source (256,10589,5,0) = some P256L10589S5O0.box := by decide +kernel
theorem sourceP256L10589S6O0 : source (256,10589,6,0) = some P256L10589S6O0.box := by decide +kernel
theorem sourceP256L10589S7O0 : source (256,10589,7,0) = some P256L10589S7O0.box := by decide +kernel
theorem sourceP256L11453S2O0 : source (256,11453,2,0) = some P256L11453S2O0.box := by decide +kernel
theorem sourceP256L11453S3O0 : source (256,11453,3,0) = some P256L11453S3O0.box := by decide +kernel
theorem sourceP256L11453S5O0 : source (256,11453,5,0) = some P256L11453S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,10364,1,0) ∨ k = (256,10388,0,0) ∨ k = (256,10388,1,0) ∨ k = (256,10388,2,0) ∨ k = (256,10388,5,0) ∨ k = (256,10388,6,0) ∨ k = (256,10388,8,0) ∨ k = (256,10388,9,0) ∨ k = (256,10388,10,0) ∨ k = (256,10589,1,0) ∨ k = (256,10589,5,0) ∨ k = (256,10589,6,0) ∨ k = (256,10589,7,0) ∨ k = (256,11453,2,0) ∨ k = (256,11453,3,0) ∨ k = (256,11453,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L10364S1O0.box = b := Option.some.inj (sourceP256L10364S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0033.rowP256L10364S1O0 p w inside
  · subst k
    have same : P256L10388S0O0.box = b := Option.some.inj (sourceP256L10388S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0033.rowP256L10388S0O0 p w inside
  · subst k
    have same : P256L10388S1O0.box = b := Option.some.inj (sourceP256L10388S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0033.rowP256L10388S1O0 p w inside
  · subst k
    have same : P256L10388S2O0.box = b := Option.some.inj (sourceP256L10388S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0033.rowP256L10388S2O0 p w inside
  · subst k
    have same : P256L10388S5O0.box = b := Option.some.inj (sourceP256L10388S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0033.rowP256L10388S5O0 p w inside
  · subst k
    have same : P256L10388S6O0.box = b := Option.some.inj (sourceP256L10388S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0033.rowP256L10388S6O0 p w inside
  · subst k
    have same : P256L10388S8O0.box = b := Option.some.inj (sourceP256L10388S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0033.rowP256L10388S8O0 p w inside
  · subst k
    have same : P256L10388S9O0.box = b := Option.some.inj (sourceP256L10388S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0033.rowP256L10388S9O0 p w inside
  · subst k
    have same : P256L10388S10O0.box = b := Option.some.inj (sourceP256L10388S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0033.rowP256L10388S10O0 p w inside
  · subst k
    have same : P256L10589S1O0.box = b := Option.some.inj (sourceP256L10589S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0033.rowP256L10589S1O0 p w inside
  · subst k
    have same : P256L10589S5O0.box = b := Option.some.inj (sourceP256L10589S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0033.rowP256L10589S5O0 p w inside
  · subst k
    have same : P256L10589S6O0.box = b := Option.some.inj (sourceP256L10589S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0033.rowP256L10589S6O0 p w inside
  · subst k
    have same : P256L10589S7O0.box = b := Option.some.inj (sourceP256L10589S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0033.rowP256L10589S7O0 p w inside
  · subst k
    have same : P256L11453S2O0.box = b := Option.some.inj (sourceP256L11453S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0033.rowP256L11453S2O0 p w inside
  · subst k
    have same : P256L11453S3O0.box = b := Option.some.inj (sourceP256L11453S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0033.rowP256L11453S3O0 p w inside
  · subst k
    have same : P256L11453S5O0.box = b := Option.some.inj (sourceP256L11453S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0033.rowP256L11453S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0033
