import Cloud.Route.Crop.AppliedLinksPart0256Block0010
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,6443,12,0),P256L6443S12O0.box),((256,6443,13,0),P256L6443S13O0.box),((256,6443,14,0),P256L6443S14O0.box),((256,6443,15,0),P256L6443S15O0.box),((256,6443,16,0),P256L6443S16O0.box),((256,6443,17,0),P256L6443S17O0.box),((256,6443,18,0),P256L6443S18O0.box),((256,6443,20,0),P256L6443S20O0.box),((256,6443,23,0),P256L6443S23O0.box),((256,6443,24,0),P256L6443S24O0.box),((256,6443,25,0),P256L6443S25O0.box),((256,6443,26,0),P256L6443S26O0.box),((256,6459,0,0),P256L6459S0O0.box),((256,6459,1,0),P256L6459S1O0.box),((256,6459,2,0),P256L6459S2O0.box),((256,6459,3,0),P256L6459S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L6443S12O0 : source (256,6443,12,0) = some P256L6443S12O0.box := by decide +kernel
theorem sourceP256L6443S13O0 : source (256,6443,13,0) = some P256L6443S13O0.box := by decide +kernel
theorem sourceP256L6443S14O0 : source (256,6443,14,0) = some P256L6443S14O0.box := by decide +kernel
theorem sourceP256L6443S15O0 : source (256,6443,15,0) = some P256L6443S15O0.box := by decide +kernel
theorem sourceP256L6443S16O0 : source (256,6443,16,0) = some P256L6443S16O0.box := by decide +kernel
theorem sourceP256L6443S17O0 : source (256,6443,17,0) = some P256L6443S17O0.box := by decide +kernel
theorem sourceP256L6443S18O0 : source (256,6443,18,0) = some P256L6443S18O0.box := by decide +kernel
theorem sourceP256L6443S20O0 : source (256,6443,20,0) = some P256L6443S20O0.box := by decide +kernel
theorem sourceP256L6443S23O0 : source (256,6443,23,0) = some P256L6443S23O0.box := by decide +kernel
theorem sourceP256L6443S24O0 : source (256,6443,24,0) = some P256L6443S24O0.box := by decide +kernel
theorem sourceP256L6443S25O0 : source (256,6443,25,0) = some P256L6443S25O0.box := by decide +kernel
theorem sourceP256L6443S26O0 : source (256,6443,26,0) = some P256L6443S26O0.box := by decide +kernel
theorem sourceP256L6459S0O0 : source (256,6459,0,0) = some P256L6459S0O0.box := by decide +kernel
theorem sourceP256L6459S1O0 : source (256,6459,1,0) = some P256L6459S1O0.box := by decide +kernel
theorem sourceP256L6459S2O0 : source (256,6459,2,0) = some P256L6459S2O0.box := by decide +kernel
theorem sourceP256L6459S3O0 : source (256,6459,3,0) = some P256L6459S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,6443,12,0) ∨ k = (256,6443,13,0) ∨ k = (256,6443,14,0) ∨ k = (256,6443,15,0) ∨ k = (256,6443,16,0) ∨ k = (256,6443,17,0) ∨ k = (256,6443,18,0) ∨ k = (256,6443,20,0) ∨ k = (256,6443,23,0) ∨ k = (256,6443,24,0) ∨ k = (256,6443,25,0) ∨ k = (256,6443,26,0) ∨ k = (256,6459,0,0) ∨ k = (256,6459,1,0) ∨ k = (256,6459,2,0) ∨ k = (256,6459,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L6443S12O0.box = b := Option.some.inj (sourceP256L6443S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0010.rowP256L6443S12O0 p w inside
  · subst k
    have same : P256L6443S13O0.box = b := Option.some.inj (sourceP256L6443S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0010.rowP256L6443S13O0 p w inside
  · subst k
    have same : P256L6443S14O0.box = b := Option.some.inj (sourceP256L6443S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0010.rowP256L6443S14O0 p w inside
  · subst k
    have same : P256L6443S15O0.box = b := Option.some.inj (sourceP256L6443S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0010.rowP256L6443S15O0 p w inside
  · subst k
    have same : P256L6443S16O0.box = b := Option.some.inj (sourceP256L6443S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0010.rowP256L6443S16O0 p w inside
  · subst k
    have same : P256L6443S17O0.box = b := Option.some.inj (sourceP256L6443S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0010.rowP256L6443S17O0 p w inside
  · subst k
    have same : P256L6443S18O0.box = b := Option.some.inj (sourceP256L6443S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0010.rowP256L6443S18O0 p w inside
  · subst k
    have same : P256L6443S20O0.box = b := Option.some.inj (sourceP256L6443S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0010.rowP256L6443S20O0 p w inside
  · subst k
    have same : P256L6443S23O0.box = b := Option.some.inj (sourceP256L6443S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0010.rowP256L6443S23O0 p w inside
  · subst k
    have same : P256L6443S24O0.box = b := Option.some.inj (sourceP256L6443S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0010.rowP256L6443S24O0 p w inside
  · subst k
    have same : P256L6443S25O0.box = b := Option.some.inj (sourceP256L6443S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0010.rowP256L6443S25O0 p w inside
  · subst k
    have same : P256L6443S26O0.box = b := Option.some.inj (sourceP256L6443S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0010.rowP256L6443S26O0 p w inside
  · subst k
    have same : P256L6459S0O0.box = b := Option.some.inj (sourceP256L6459S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0010.rowP256L6459S0O0 p w inside
  · subst k
    have same : P256L6459S1O0.box = b := Option.some.inj (sourceP256L6459S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0010.rowP256L6459S1O0 p w inside
  · subst k
    have same : P256L6459S2O0.box = b := Option.some.inj (sourceP256L6459S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0010.rowP256L6459S2O0 p w inside
  · subst k
    have same : P256L6459S3O0.box = b := Option.some.inj (sourceP256L6459S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0010.rowP256L6459S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0010
