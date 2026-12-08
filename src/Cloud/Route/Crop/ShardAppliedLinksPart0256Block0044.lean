import Cloud.Route.Crop.AppliedLinksPart0256Block0044
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0044
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,13085,1,0),P256L13085S1O0.box),((256,13085,2,0),P256L13085S2O0.box),((256,13085,7,0),P256L13085S7O0.box),((256,13085,8,0),P256L13085S8O0.box),((256,13085,9,0),P256L13085S9O0.box),((256,13085,10,0),P256L13085S10O0.box),((256,13085,11,0),P256L13085S11O0.box),((256,13097,0,0),P256L13097S0O0.box),((256,13097,3,0),P256L13097S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L13085S1O0 : source (256,13085,1,0) = some P256L13085S1O0.box := by decide +kernel
theorem sourceP256L13085S2O0 : source (256,13085,2,0) = some P256L13085S2O0.box := by decide +kernel
theorem sourceP256L13085S7O0 : source (256,13085,7,0) = some P256L13085S7O0.box := by decide +kernel
theorem sourceP256L13085S8O0 : source (256,13085,8,0) = some P256L13085S8O0.box := by decide +kernel
theorem sourceP256L13085S9O0 : source (256,13085,9,0) = some P256L13085S9O0.box := by decide +kernel
theorem sourceP256L13085S10O0 : source (256,13085,10,0) = some P256L13085S10O0.box := by decide +kernel
theorem sourceP256L13085S11O0 : source (256,13085,11,0) = some P256L13085S11O0.box := by decide +kernel
theorem sourceP256L13097S0O0 : source (256,13097,0,0) = some P256L13097S0O0.box := by decide +kernel
theorem sourceP256L13097S3O0 : source (256,13097,3,0) = some P256L13097S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,13085,1,0) ∨ k = (256,13085,2,0) ∨ k = (256,13085,7,0) ∨ k = (256,13085,8,0) ∨ k = (256,13085,9,0) ∨ k = (256,13085,10,0) ∨ k = (256,13085,11,0) ∨ k = (256,13097,0,0) ∨ k = (256,13097,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · subst k
    have same : P256L13085S1O0.box = b := Option.some.inj (sourceP256L13085S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0044.rowP256L13085S1O0 p w inside
  · subst k
    have same : P256L13085S2O0.box = b := Option.some.inj (sourceP256L13085S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0044.rowP256L13085S2O0 p w inside
  · subst k
    have same : P256L13085S7O0.box = b := Option.some.inj (sourceP256L13085S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0044.rowP256L13085S7O0 p w inside
  · subst k
    have same : P256L13085S8O0.box = b := Option.some.inj (sourceP256L13085S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0044.rowP256L13085S8O0 p w inside
  · subst k
    have same : P256L13085S9O0.box = b := Option.some.inj (sourceP256L13085S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0044.rowP256L13085S9O0 p w inside
  · subst k
    have same : P256L13085S10O0.box = b := Option.some.inj (sourceP256L13085S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0044.rowP256L13085S10O0 p w inside
  · subst k
    have same : P256L13085S11O0.box = b := Option.some.inj (sourceP256L13085S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0044.rowP256L13085S11O0 p w inside
  · subst k
    have same : P256L13097S0O0.box = b := Option.some.inj (sourceP256L13097S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0044.rowP256L13097S0O0 p w inside
  · subst k
    have same : P256L13097S3O0.box = b := Option.some.inj (sourceP256L13097S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0044.rowP256L13097S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0044
