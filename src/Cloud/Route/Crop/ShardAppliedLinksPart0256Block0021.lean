import Cloud.Route.Crop.AppliedLinksPart0256Block0021
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0021
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,8976,13,0),P256L8976S13O0.box),((256,8976,14,0),P256L8976S14O0.box),((256,8976,15,0),P256L8976S15O0.box),((256,8976,16,0),P256L8976S16O0.box),((256,8976,17,0),P256L8976S17O0.box),((256,8976,18,0),P256L8976S18O0.box),((256,8976,20,0),P256L8976S20O0.box),((256,8981,0,0),P256L8981S0O0.box),((256,8981,1,0),P256L8981S1O0.box),((256,8981,2,0),P256L8981S2O0.box),((256,8981,4,0),P256L8981S4O0.box),((256,8981,5,0),P256L8981S5O0.box),((256,8994,0,0),P256L8994S0O0.box),((256,8994,1,0),P256L8994S1O0.box),((256,8994,2,0),P256L8994S2O0.box),((256,8994,3,0),P256L8994S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L8976S13O0 : source (256,8976,13,0) = some P256L8976S13O0.box := by decide +kernel
theorem sourceP256L8976S14O0 : source (256,8976,14,0) = some P256L8976S14O0.box := by decide +kernel
theorem sourceP256L8976S15O0 : source (256,8976,15,0) = some P256L8976S15O0.box := by decide +kernel
theorem sourceP256L8976S16O0 : source (256,8976,16,0) = some P256L8976S16O0.box := by decide +kernel
theorem sourceP256L8976S17O0 : source (256,8976,17,0) = some P256L8976S17O0.box := by decide +kernel
theorem sourceP256L8976S18O0 : source (256,8976,18,0) = some P256L8976S18O0.box := by decide +kernel
theorem sourceP256L8976S20O0 : source (256,8976,20,0) = some P256L8976S20O0.box := by decide +kernel
theorem sourceP256L8981S0O0 : source (256,8981,0,0) = some P256L8981S0O0.box := by decide +kernel
theorem sourceP256L8981S1O0 : source (256,8981,1,0) = some P256L8981S1O0.box := by decide +kernel
theorem sourceP256L8981S2O0 : source (256,8981,2,0) = some P256L8981S2O0.box := by decide +kernel
theorem sourceP256L8981S4O0 : source (256,8981,4,0) = some P256L8981S4O0.box := by decide +kernel
theorem sourceP256L8981S5O0 : source (256,8981,5,0) = some P256L8981S5O0.box := by decide +kernel
theorem sourceP256L8994S0O0 : source (256,8994,0,0) = some P256L8994S0O0.box := by decide +kernel
theorem sourceP256L8994S1O0 : source (256,8994,1,0) = some P256L8994S1O0.box := by decide +kernel
theorem sourceP256L8994S2O0 : source (256,8994,2,0) = some P256L8994S2O0.box := by decide +kernel
theorem sourceP256L8994S3O0 : source (256,8994,3,0) = some P256L8994S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,8976,13,0) ∨ k = (256,8976,14,0) ∨ k = (256,8976,15,0) ∨ k = (256,8976,16,0) ∨ k = (256,8976,17,0) ∨ k = (256,8976,18,0) ∨ k = (256,8976,20,0) ∨ k = (256,8981,0,0) ∨ k = (256,8981,1,0) ∨ k = (256,8981,2,0) ∨ k = (256,8981,4,0) ∨ k = (256,8981,5,0) ∨ k = (256,8994,0,0) ∨ k = (256,8994,1,0) ∨ k = (256,8994,2,0) ∨ k = (256,8994,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L8976S13O0.box = b := Option.some.inj (sourceP256L8976S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0021.rowP256L8976S13O0 p w inside
  · subst k
    have same : P256L8976S14O0.box = b := Option.some.inj (sourceP256L8976S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0021.rowP256L8976S14O0 p w inside
  · subst k
    have same : P256L8976S15O0.box = b := Option.some.inj (sourceP256L8976S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0021.rowP256L8976S15O0 p w inside
  · subst k
    have same : P256L8976S16O0.box = b := Option.some.inj (sourceP256L8976S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0021.rowP256L8976S16O0 p w inside
  · subst k
    have same : P256L8976S17O0.box = b := Option.some.inj (sourceP256L8976S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0021.rowP256L8976S17O0 p w inside
  · subst k
    have same : P256L8976S18O0.box = b := Option.some.inj (sourceP256L8976S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0021.rowP256L8976S18O0 p w inside
  · subst k
    have same : P256L8976S20O0.box = b := Option.some.inj (sourceP256L8976S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0021.rowP256L8976S20O0 p w inside
  · subst k
    have same : P256L8981S0O0.box = b := Option.some.inj (sourceP256L8981S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0021.rowP256L8981S0O0 p w inside
  · subst k
    have same : P256L8981S1O0.box = b := Option.some.inj (sourceP256L8981S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0021.rowP256L8981S1O0 p w inside
  · subst k
    have same : P256L8981S2O0.box = b := Option.some.inj (sourceP256L8981S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0021.rowP256L8981S2O0 p w inside
  · subst k
    have same : P256L8981S4O0.box = b := Option.some.inj (sourceP256L8981S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0021.rowP256L8981S4O0 p w inside
  · subst k
    have same : P256L8981S5O0.box = b := Option.some.inj (sourceP256L8981S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0021.rowP256L8981S5O0 p w inside
  · subst k
    have same : P256L8994S0O0.box = b := Option.some.inj (sourceP256L8994S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0021.rowP256L8994S0O0 p w inside
  · subst k
    have same : P256L8994S1O0.box = b := Option.some.inj (sourceP256L8994S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0021.rowP256L8994S1O0 p w inside
  · subst k
    have same : P256L8994S2O0.box = b := Option.some.inj (sourceP256L8994S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0021.rowP256L8994S2O0 p w inside
  · subst k
    have same : P256L8994S3O0.box = b := Option.some.inj (sourceP256L8994S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0021.rowP256L8994S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0021
