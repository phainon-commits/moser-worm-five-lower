import Cloud.Route.Crop.AppliedLinksPart0256Block0015
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0015
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,6865,5,0),P256L6865S5O0.box),((256,6865,6,0),P256L6865S6O0.box),((256,6865,7,0),P256L6865S7O0.box),((256,6887,0,0),P256L6887S0O0.box),((256,7336,2,0),P256L7336S2O0.box),((256,7336,3,0),P256L7336S3O0.box),((256,7893,0,0),P256L7893S0O0.box),((256,7893,2,0),P256L7893S2O0.box),((256,7893,3,0),P256L7893S3O0.box),((256,7893,5,0),P256L7893S5O0.box),((256,7901,0,0),P256L7901S0O0.box),((256,7901,1,0),P256L7901S1O0.box),((256,7955,0,0),P256L7955S0O0.box),((256,7955,1,0),P256L7955S1O0.box),((256,7955,7,0),P256L7955S7O0.box),((256,7955,9,0),P256L7955S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L6865S5O0 : source (256,6865,5,0) = some P256L6865S5O0.box := by decide +kernel
theorem sourceP256L6865S6O0 : source (256,6865,6,0) = some P256L6865S6O0.box := by decide +kernel
theorem sourceP256L6865S7O0 : source (256,6865,7,0) = some P256L6865S7O0.box := by decide +kernel
theorem sourceP256L6887S0O0 : source (256,6887,0,0) = some P256L6887S0O0.box := by decide +kernel
theorem sourceP256L7336S2O0 : source (256,7336,2,0) = some P256L7336S2O0.box := by decide +kernel
theorem sourceP256L7336S3O0 : source (256,7336,3,0) = some P256L7336S3O0.box := by decide +kernel
theorem sourceP256L7893S0O0 : source (256,7893,0,0) = some P256L7893S0O0.box := by decide +kernel
theorem sourceP256L7893S2O0 : source (256,7893,2,0) = some P256L7893S2O0.box := by decide +kernel
theorem sourceP256L7893S3O0 : source (256,7893,3,0) = some P256L7893S3O0.box := by decide +kernel
theorem sourceP256L7893S5O0 : source (256,7893,5,0) = some P256L7893S5O0.box := by decide +kernel
theorem sourceP256L7901S0O0 : source (256,7901,0,0) = some P256L7901S0O0.box := by decide +kernel
theorem sourceP256L7901S1O0 : source (256,7901,1,0) = some P256L7901S1O0.box := by decide +kernel
theorem sourceP256L7955S0O0 : source (256,7955,0,0) = some P256L7955S0O0.box := by decide +kernel
theorem sourceP256L7955S1O0 : source (256,7955,1,0) = some P256L7955S1O0.box := by decide +kernel
theorem sourceP256L7955S7O0 : source (256,7955,7,0) = some P256L7955S7O0.box := by decide +kernel
theorem sourceP256L7955S9O0 : source (256,7955,9,0) = some P256L7955S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,6865,5,0) ∨ k = (256,6865,6,0) ∨ k = (256,6865,7,0) ∨ k = (256,6887,0,0) ∨ k = (256,7336,2,0) ∨ k = (256,7336,3,0) ∨ k = (256,7893,0,0) ∨ k = (256,7893,2,0) ∨ k = (256,7893,3,0) ∨ k = (256,7893,5,0) ∨ k = (256,7901,0,0) ∨ k = (256,7901,1,0) ∨ k = (256,7955,0,0) ∨ k = (256,7955,1,0) ∨ k = (256,7955,7,0) ∨ k = (256,7955,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L6865S5O0.box = b := Option.some.inj (sourceP256L6865S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0015.rowP256L6865S5O0 p w inside
  · subst k
    have same : P256L6865S6O0.box = b := Option.some.inj (sourceP256L6865S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0015.rowP256L6865S6O0 p w inside
  · subst k
    have same : P256L6865S7O0.box = b := Option.some.inj (sourceP256L6865S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0015.rowP256L6865S7O0 p w inside
  · subst k
    have same : P256L6887S0O0.box = b := Option.some.inj (sourceP256L6887S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0015.rowP256L6887S0O0 p w inside
  · subst k
    have same : P256L7336S2O0.box = b := Option.some.inj (sourceP256L7336S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0015.rowP256L7336S2O0 p w inside
  · subst k
    have same : P256L7336S3O0.box = b := Option.some.inj (sourceP256L7336S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0015.rowP256L7336S3O0 p w inside
  · subst k
    have same : P256L7893S0O0.box = b := Option.some.inj (sourceP256L7893S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0015.rowP256L7893S0O0 p w inside
  · subst k
    have same : P256L7893S2O0.box = b := Option.some.inj (sourceP256L7893S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0015.rowP256L7893S2O0 p w inside
  · subst k
    have same : P256L7893S3O0.box = b := Option.some.inj (sourceP256L7893S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0015.rowP256L7893S3O0 p w inside
  · subst k
    have same : P256L7893S5O0.box = b := Option.some.inj (sourceP256L7893S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0015.rowP256L7893S5O0 p w inside
  · subst k
    have same : P256L7901S0O0.box = b := Option.some.inj (sourceP256L7901S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0015.rowP256L7901S0O0 p w inside
  · subst k
    have same : P256L7901S1O0.box = b := Option.some.inj (sourceP256L7901S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0015.rowP256L7901S1O0 p w inside
  · subst k
    have same : P256L7955S0O0.box = b := Option.some.inj (sourceP256L7955S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0015.rowP256L7955S0O0 p w inside
  · subst k
    have same : P256L7955S1O0.box = b := Option.some.inj (sourceP256L7955S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0015.rowP256L7955S1O0 p w inside
  · subst k
    have same : P256L7955S7O0.box = b := Option.some.inj (sourceP256L7955S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0015.rowP256L7955S7O0 p w inside
  · subst k
    have same : P256L7955S9O0.box = b := Option.some.inj (sourceP256L7955S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0015.rowP256L7955S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0015
