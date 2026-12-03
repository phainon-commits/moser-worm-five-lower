import Cloud.Route.Crop.AppliedLinksPart0671Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0671Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((671,459,1,0),P671L459S1O0.box),((671,459,2,0),P671L459S2O0.box),((671,459,3,0),P671L459S3O0.box),((671,459,8,0),P671L459S8O0.box),((671,507,0,0),P671L507S0O0.box),((671,507,1,0),P671L507S1O0.box),((671,507,2,0),P671L507S2O0.box),((671,507,3,0),P671L507S3O0.box),((671,507,4,0),P671L507S4O0.box),((671,761,0,0),P671L761S0O0.box),((671,761,1,0),P671L761S1O0.box),((671,761,2,0),P671L761S2O0.box),((671,761,3,0),P671L761S3O0.box),((671,761,4,0),P671L761S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP671L459S1O0 : source (671,459,1,0) = some P671L459S1O0.box := by decide +kernel
theorem sourceP671L459S2O0 : source (671,459,2,0) = some P671L459S2O0.box := by decide +kernel
theorem sourceP671L459S3O0 : source (671,459,3,0) = some P671L459S3O0.box := by decide +kernel
theorem sourceP671L459S8O0 : source (671,459,8,0) = some P671L459S8O0.box := by decide +kernel
theorem sourceP671L507S0O0 : source (671,507,0,0) = some P671L507S0O0.box := by decide +kernel
theorem sourceP671L507S1O0 : source (671,507,1,0) = some P671L507S1O0.box := by decide +kernel
theorem sourceP671L507S2O0 : source (671,507,2,0) = some P671L507S2O0.box := by decide +kernel
theorem sourceP671L507S3O0 : source (671,507,3,0) = some P671L507S3O0.box := by decide +kernel
theorem sourceP671L507S4O0 : source (671,507,4,0) = some P671L507S4O0.box := by decide +kernel
theorem sourceP671L761S0O0 : source (671,761,0,0) = some P671L761S0O0.box := by decide +kernel
theorem sourceP671L761S1O0 : source (671,761,1,0) = some P671L761S1O0.box := by decide +kernel
theorem sourceP671L761S2O0 : source (671,761,2,0) = some P671L761S2O0.box := by decide +kernel
theorem sourceP671L761S3O0 : source (671,761,3,0) = some P671L761S3O0.box := by decide +kernel
theorem sourceP671L761S4O0 : source (671,761,4,0) = some P671L761S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (671,459,1,0) ∨ k = (671,459,2,0) ∨ k = (671,459,3,0) ∨ k = (671,459,8,0) ∨ k = (671,507,0,0) ∨ k = (671,507,1,0) ∨ k = (671,507,2,0) ∨ k = (671,507,3,0) ∨ k = (671,507,4,0) ∨ k = (671,761,0,0) ∨ k = (671,761,1,0) ∨ k = (671,761,2,0) ∨ k = (671,761,3,0) ∨ k = (671,761,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0671.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
  · subst k
    have same : P671L459S1O0.box = b := Option.some.inj (sourceP671L459S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0003.rowP671L459S1O0 p w inside
  · subst k
    have same : P671L459S2O0.box = b := Option.some.inj (sourceP671L459S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0003.rowP671L459S2O0 p w inside
  · subst k
    have same : P671L459S3O0.box = b := Option.some.inj (sourceP671L459S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0003.rowP671L459S3O0 p w inside
  · subst k
    have same : P671L459S8O0.box = b := Option.some.inj (sourceP671L459S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0003.rowP671L459S8O0 p w inside
  · subst k
    have same : P671L507S0O0.box = b := Option.some.inj (sourceP671L507S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0003.rowP671L507S0O0 p w inside
  · subst k
    have same : P671L507S1O0.box = b := Option.some.inj (sourceP671L507S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0003.rowP671L507S1O0 p w inside
  · subst k
    have same : P671L507S2O0.box = b := Option.some.inj (sourceP671L507S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0003.rowP671L507S2O0 p w inside
  · subst k
    have same : P671L507S3O0.box = b := Option.some.inj (sourceP671L507S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0003.rowP671L507S3O0 p w inside
  · subst k
    have same : P671L507S4O0.box = b := Option.some.inj (sourceP671L507S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0003.rowP671L507S4O0 p w inside
  · subst k
    have same : P671L761S0O0.box = b := Option.some.inj (sourceP671L761S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0003.rowP671L761S0O0 p w inside
  · subst k
    have same : P671L761S1O0.box = b := Option.some.inj (sourceP671L761S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0003.rowP671L761S1O0 p w inside
  · subst k
    have same : P671L761S2O0.box = b := Option.some.inj (sourceP671L761S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0003.rowP671L761S2O0 p w inside
  · subst k
    have same : P671L761S3O0.box = b := Option.some.inj (sourceP671L761S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0003.rowP671L761S3O0 p w inside
  · subst k
    have same : P671L761S4O0.box = b := Option.some.inj (sourceP671L761S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0003.rowP671L761S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0671Block0003
