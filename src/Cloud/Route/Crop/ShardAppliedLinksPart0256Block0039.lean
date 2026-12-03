import Cloud.Route.Crop.AppliedLinksPart0256Block0039
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0039
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,12767,2,0),P256L12767S2O0.box),((256,12767,3,0),P256L12767S3O0.box),((256,12769,0,0),P256L12769S0O0.box),((256,12769,1,0),P256L12769S1O0.box),((256,12771,0,0),P256L12771S0O0.box),((256,12777,4,0),P256L12777S4O0.box),((256,12777,8,0),P256L12777S8O0.box),((256,12779,0,0),P256L12779S0O0.box),((256,12779,1,0),P256L12779S1O0.box),((256,12779,2,0),P256L12779S2O0.box),((256,12779,3,0),P256L12779S3O0.box),((256,12779,4,0),P256L12779S4O0.box),((256,12779,5,0),P256L12779S5O0.box),((256,12779,6,0),P256L12779S6O0.box),((256,12779,7,0),P256L12779S7O0.box),((256,12779,8,0),P256L12779S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L12767S2O0 : source (256,12767,2,0) = some P256L12767S2O0.box := by decide +kernel
theorem sourceP256L12767S3O0 : source (256,12767,3,0) = some P256L12767S3O0.box := by decide +kernel
theorem sourceP256L12769S0O0 : source (256,12769,0,0) = some P256L12769S0O0.box := by decide +kernel
theorem sourceP256L12769S1O0 : source (256,12769,1,0) = some P256L12769S1O0.box := by decide +kernel
theorem sourceP256L12771S0O0 : source (256,12771,0,0) = some P256L12771S0O0.box := by decide +kernel
theorem sourceP256L12777S4O0 : source (256,12777,4,0) = some P256L12777S4O0.box := by decide +kernel
theorem sourceP256L12777S8O0 : source (256,12777,8,0) = some P256L12777S8O0.box := by decide +kernel
theorem sourceP256L12779S0O0 : source (256,12779,0,0) = some P256L12779S0O0.box := by decide +kernel
theorem sourceP256L12779S1O0 : source (256,12779,1,0) = some P256L12779S1O0.box := by decide +kernel
theorem sourceP256L12779S2O0 : source (256,12779,2,0) = some P256L12779S2O0.box := by decide +kernel
theorem sourceP256L12779S3O0 : source (256,12779,3,0) = some P256L12779S3O0.box := by decide +kernel
theorem sourceP256L12779S4O0 : source (256,12779,4,0) = some P256L12779S4O0.box := by decide +kernel
theorem sourceP256L12779S5O0 : source (256,12779,5,0) = some P256L12779S5O0.box := by decide +kernel
theorem sourceP256L12779S6O0 : source (256,12779,6,0) = some P256L12779S6O0.box := by decide +kernel
theorem sourceP256L12779S7O0 : source (256,12779,7,0) = some P256L12779S7O0.box := by decide +kernel
theorem sourceP256L12779S8O0 : source (256,12779,8,0) = some P256L12779S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,12767,2,0) ∨ k = (256,12767,3,0) ∨ k = (256,12769,0,0) ∨ k = (256,12769,1,0) ∨ k = (256,12771,0,0) ∨ k = (256,12777,4,0) ∨ k = (256,12777,8,0) ∨ k = (256,12779,0,0) ∨ k = (256,12779,1,0) ∨ k = (256,12779,2,0) ∨ k = (256,12779,3,0) ∨ k = (256,12779,4,0) ∨ k = (256,12779,5,0) ∨ k = (256,12779,6,0) ∨ k = (256,12779,7,0) ∨ k = (256,12779,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L12767S2O0.box = b := Option.some.inj (sourceP256L12767S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0039.rowP256L12767S2O0 p w inside
  · subst k
    have same : P256L12767S3O0.box = b := Option.some.inj (sourceP256L12767S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0039.rowP256L12767S3O0 p w inside
  · subst k
    have same : P256L12769S0O0.box = b := Option.some.inj (sourceP256L12769S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0039.rowP256L12769S0O0 p w inside
  · subst k
    have same : P256L12769S1O0.box = b := Option.some.inj (sourceP256L12769S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0039.rowP256L12769S1O0 p w inside
  · subst k
    have same : P256L12771S0O0.box = b := Option.some.inj (sourceP256L12771S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0039.rowP256L12771S0O0 p w inside
  · subst k
    have same : P256L12777S4O0.box = b := Option.some.inj (sourceP256L12777S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0039.rowP256L12777S4O0 p w inside
  · subst k
    have same : P256L12777S8O0.box = b := Option.some.inj (sourceP256L12777S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0039.rowP256L12777S8O0 p w inside
  · subst k
    have same : P256L12779S0O0.box = b := Option.some.inj (sourceP256L12779S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0039.rowP256L12779S0O0 p w inside
  · subst k
    have same : P256L12779S1O0.box = b := Option.some.inj (sourceP256L12779S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0039.rowP256L12779S1O0 p w inside
  · subst k
    have same : P256L12779S2O0.box = b := Option.some.inj (sourceP256L12779S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0039.rowP256L12779S2O0 p w inside
  · subst k
    have same : P256L12779S3O0.box = b := Option.some.inj (sourceP256L12779S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0039.rowP256L12779S3O0 p w inside
  · subst k
    have same : P256L12779S4O0.box = b := Option.some.inj (sourceP256L12779S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0039.rowP256L12779S4O0 p w inside
  · subst k
    have same : P256L12779S5O0.box = b := Option.some.inj (sourceP256L12779S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0039.rowP256L12779S5O0 p w inside
  · subst k
    have same : P256L12779S6O0.box = b := Option.some.inj (sourceP256L12779S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0039.rowP256L12779S6O0 p w inside
  · subst k
    have same : P256L12779S7O0.box = b := Option.some.inj (sourceP256L12779S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0039.rowP256L12779S7O0 p w inside
  · subst k
    have same : P256L12779S8O0.box = b := Option.some.inj (sourceP256L12779S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0039.rowP256L12779S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0039
