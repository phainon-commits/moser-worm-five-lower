import Cloud.Route.Crop.AppliedLinksPart0256Block0011
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,6459,4,0),P256L6459S4O0.box),((256,6459,5,0),P256L6459S5O0.box),((256,6459,6,0),P256L6459S6O0.box),((256,6459,7,0),P256L6459S7O0.box),((256,6505,0,0),P256L6505S0O0.box),((256,6505,1,0),P256L6505S1O0.box),((256,6541,0,0),P256L6541S0O0.box),((256,6541,1,0),P256L6541S1O0.box),((256,6541,2,0),P256L6541S2O0.box),((256,6541,3,0),P256L6541S3O0.box),((256,6541,4,0),P256L6541S4O0.box),((256,6541,5,0),P256L6541S5O0.box),((256,6576,0,0),P256L6576S0O0.box),((256,6576,1,0),P256L6576S1O0.box),((256,6576,2,0),P256L6576S2O0.box),((256,6576,3,0),P256L6576S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L6459S4O0 : source (256,6459,4,0) = some P256L6459S4O0.box := by decide +kernel
theorem sourceP256L6459S5O0 : source (256,6459,5,0) = some P256L6459S5O0.box := by decide +kernel
theorem sourceP256L6459S6O0 : source (256,6459,6,0) = some P256L6459S6O0.box := by decide +kernel
theorem sourceP256L6459S7O0 : source (256,6459,7,0) = some P256L6459S7O0.box := by decide +kernel
theorem sourceP256L6505S0O0 : source (256,6505,0,0) = some P256L6505S0O0.box := by decide +kernel
theorem sourceP256L6505S1O0 : source (256,6505,1,0) = some P256L6505S1O0.box := by decide +kernel
theorem sourceP256L6541S0O0 : source (256,6541,0,0) = some P256L6541S0O0.box := by decide +kernel
theorem sourceP256L6541S1O0 : source (256,6541,1,0) = some P256L6541S1O0.box := by decide +kernel
theorem sourceP256L6541S2O0 : source (256,6541,2,0) = some P256L6541S2O0.box := by decide +kernel
theorem sourceP256L6541S3O0 : source (256,6541,3,0) = some P256L6541S3O0.box := by decide +kernel
theorem sourceP256L6541S4O0 : source (256,6541,4,0) = some P256L6541S4O0.box := by decide +kernel
theorem sourceP256L6541S5O0 : source (256,6541,5,0) = some P256L6541S5O0.box := by decide +kernel
theorem sourceP256L6576S0O0 : source (256,6576,0,0) = some P256L6576S0O0.box := by decide +kernel
theorem sourceP256L6576S1O0 : source (256,6576,1,0) = some P256L6576S1O0.box := by decide +kernel
theorem sourceP256L6576S2O0 : source (256,6576,2,0) = some P256L6576S2O0.box := by decide +kernel
theorem sourceP256L6576S3O0 : source (256,6576,3,0) = some P256L6576S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,6459,4,0) ∨ k = (256,6459,5,0) ∨ k = (256,6459,6,0) ∨ k = (256,6459,7,0) ∨ k = (256,6505,0,0) ∨ k = (256,6505,1,0) ∨ k = (256,6541,0,0) ∨ k = (256,6541,1,0) ∨ k = (256,6541,2,0) ∨ k = (256,6541,3,0) ∨ k = (256,6541,4,0) ∨ k = (256,6541,5,0) ∨ k = (256,6576,0,0) ∨ k = (256,6576,1,0) ∨ k = (256,6576,2,0) ∨ k = (256,6576,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L6459S4O0.box = b := Option.some.inj (sourceP256L6459S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0011.rowP256L6459S4O0 p w inside
  · subst k
    have same : P256L6459S5O0.box = b := Option.some.inj (sourceP256L6459S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0011.rowP256L6459S5O0 p w inside
  · subst k
    have same : P256L6459S6O0.box = b := Option.some.inj (sourceP256L6459S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0011.rowP256L6459S6O0 p w inside
  · subst k
    have same : P256L6459S7O0.box = b := Option.some.inj (sourceP256L6459S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0011.rowP256L6459S7O0 p w inside
  · subst k
    have same : P256L6505S0O0.box = b := Option.some.inj (sourceP256L6505S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0011.rowP256L6505S0O0 p w inside
  · subst k
    have same : P256L6505S1O0.box = b := Option.some.inj (sourceP256L6505S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0011.rowP256L6505S1O0 p w inside
  · subst k
    have same : P256L6541S0O0.box = b := Option.some.inj (sourceP256L6541S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0011.rowP256L6541S0O0 p w inside
  · subst k
    have same : P256L6541S1O0.box = b := Option.some.inj (sourceP256L6541S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0011.rowP256L6541S1O0 p w inside
  · subst k
    have same : P256L6541S2O0.box = b := Option.some.inj (sourceP256L6541S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0011.rowP256L6541S2O0 p w inside
  · subst k
    have same : P256L6541S3O0.box = b := Option.some.inj (sourceP256L6541S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0011.rowP256L6541S3O0 p w inside
  · subst k
    have same : P256L6541S4O0.box = b := Option.some.inj (sourceP256L6541S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0011.rowP256L6541S4O0 p w inside
  · subst k
    have same : P256L6541S5O0.box = b := Option.some.inj (sourceP256L6541S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0011.rowP256L6541S5O0 p w inside
  · subst k
    have same : P256L6576S0O0.box = b := Option.some.inj (sourceP256L6576S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0011.rowP256L6576S0O0 p w inside
  · subst k
    have same : P256L6576S1O0.box = b := Option.some.inj (sourceP256L6576S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0011.rowP256L6576S1O0 p w inside
  · subst k
    have same : P256L6576S2O0.box = b := Option.some.inj (sourceP256L6576S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0011.rowP256L6576S2O0 p w inside
  · subst k
    have same : P256L6576S3O0.box = b := Option.some.inj (sourceP256L6576S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0011.rowP256L6576S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0011
