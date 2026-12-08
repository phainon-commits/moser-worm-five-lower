import Cloud.Route.Crop.AppliedLinksPart0256Block0030
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0030
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,10279,7,0),P256L10279S7O0.box),((256,10279,8,0),P256L10279S8O0.box),((256,10279,11,0),P256L10279S11O0.box),((256,10279,12,0),P256L10279S12O0.box),((256,10279,13,0),P256L10279S13O0.box),((256,10279,14,0),P256L10279S14O0.box),((256,10279,15,0),P256L10279S15O0.box),((256,10279,16,0),P256L10279S16O0.box),((256,10279,18,0),P256L10279S18O0.box),((256,10279,21,0),P256L10279S21O0.box),((256,10279,22,0),P256L10279S22O0.box),((256,10279,23,0),P256L10279S23O0.box),((256,10279,24,0),P256L10279S24O0.box),((256,10280,1,0),P256L10280S1O0.box),((256,10280,2,0),P256L10280S2O0.box),((256,10280,3,0),P256L10280S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L10279S7O0 : source (256,10279,7,0) = some P256L10279S7O0.box := by decide +kernel
theorem sourceP256L10279S8O0 : source (256,10279,8,0) = some P256L10279S8O0.box := by decide +kernel
theorem sourceP256L10279S11O0 : source (256,10279,11,0) = some P256L10279S11O0.box := by decide +kernel
theorem sourceP256L10279S12O0 : source (256,10279,12,0) = some P256L10279S12O0.box := by decide +kernel
theorem sourceP256L10279S13O0 : source (256,10279,13,0) = some P256L10279S13O0.box := by decide +kernel
theorem sourceP256L10279S14O0 : source (256,10279,14,0) = some P256L10279S14O0.box := by decide +kernel
theorem sourceP256L10279S15O0 : source (256,10279,15,0) = some P256L10279S15O0.box := by decide +kernel
theorem sourceP256L10279S16O0 : source (256,10279,16,0) = some P256L10279S16O0.box := by decide +kernel
theorem sourceP256L10279S18O0 : source (256,10279,18,0) = some P256L10279S18O0.box := by decide +kernel
theorem sourceP256L10279S21O0 : source (256,10279,21,0) = some P256L10279S21O0.box := by decide +kernel
theorem sourceP256L10279S22O0 : source (256,10279,22,0) = some P256L10279S22O0.box := by decide +kernel
theorem sourceP256L10279S23O0 : source (256,10279,23,0) = some P256L10279S23O0.box := by decide +kernel
theorem sourceP256L10279S24O0 : source (256,10279,24,0) = some P256L10279S24O0.box := by decide +kernel
theorem sourceP256L10280S1O0 : source (256,10280,1,0) = some P256L10280S1O0.box := by decide +kernel
theorem sourceP256L10280S2O0 : source (256,10280,2,0) = some P256L10280S2O0.box := by decide +kernel
theorem sourceP256L10280S3O0 : source (256,10280,3,0) = some P256L10280S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,10279,7,0) ∨ k = (256,10279,8,0) ∨ k = (256,10279,11,0) ∨ k = (256,10279,12,0) ∨ k = (256,10279,13,0) ∨ k = (256,10279,14,0) ∨ k = (256,10279,15,0) ∨ k = (256,10279,16,0) ∨ k = (256,10279,18,0) ∨ k = (256,10279,21,0) ∨ k = (256,10279,22,0) ∨ k = (256,10279,23,0) ∨ k = (256,10279,24,0) ∨ k = (256,10280,1,0) ∨ k = (256,10280,2,0) ∨ k = (256,10280,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L10279S7O0.box = b := Option.some.inj (sourceP256L10279S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0030.rowP256L10279S7O0 p w inside
  · subst k
    have same : P256L10279S8O0.box = b := Option.some.inj (sourceP256L10279S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0030.rowP256L10279S8O0 p w inside
  · subst k
    have same : P256L10279S11O0.box = b := Option.some.inj (sourceP256L10279S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0030.rowP256L10279S11O0 p w inside
  · subst k
    have same : P256L10279S12O0.box = b := Option.some.inj (sourceP256L10279S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0030.rowP256L10279S12O0 p w inside
  · subst k
    have same : P256L10279S13O0.box = b := Option.some.inj (sourceP256L10279S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0030.rowP256L10279S13O0 p w inside
  · subst k
    have same : P256L10279S14O0.box = b := Option.some.inj (sourceP256L10279S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0030.rowP256L10279S14O0 p w inside
  · subst k
    have same : P256L10279S15O0.box = b := Option.some.inj (sourceP256L10279S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0030.rowP256L10279S15O0 p w inside
  · subst k
    have same : P256L10279S16O0.box = b := Option.some.inj (sourceP256L10279S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0030.rowP256L10279S16O0 p w inside
  · subst k
    have same : P256L10279S18O0.box = b := Option.some.inj (sourceP256L10279S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0030.rowP256L10279S18O0 p w inside
  · subst k
    have same : P256L10279S21O0.box = b := Option.some.inj (sourceP256L10279S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0030.rowP256L10279S21O0 p w inside
  · subst k
    have same : P256L10279S22O0.box = b := Option.some.inj (sourceP256L10279S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0030.rowP256L10279S22O0 p w inside
  · subst k
    have same : P256L10279S23O0.box = b := Option.some.inj (sourceP256L10279S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0030.rowP256L10279S23O0 p w inside
  · subst k
    have same : P256L10279S24O0.box = b := Option.some.inj (sourceP256L10279S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0030.rowP256L10279S24O0 p w inside
  · subst k
    have same : P256L10280S1O0.box = b := Option.some.inj (sourceP256L10280S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0030.rowP256L10280S1O0 p w inside
  · subst k
    have same : P256L10280S2O0.box = b := Option.some.inj (sourceP256L10280S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0030.rowP256L10280S2O0 p w inside
  · subst k
    have same : P256L10280S3O0.box = b := Option.some.inj (sourceP256L10280S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0030.rowP256L10280S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0030
