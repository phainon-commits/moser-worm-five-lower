import Cloud.Route.Crop.AppliedLinksPart0256Block0029
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0029
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,10258,12,0),P256L10258S12O0.box),((256,10258,13,0),P256L10258S13O0.box),((256,10258,14,0),P256L10258S14O0.box),((256,10258,15,0),P256L10258S15O0.box),((256,10258,16,0),P256L10258S16O0.box),((256,10258,17,0),P256L10258S17O0.box),((256,10258,18,0),P256L10258S18O0.box),((256,10258,19,0),P256L10258S19O0.box),((256,10258,22,0),P256L10258S22O0.box),((256,10258,23,0),P256L10258S23O0.box),((256,10279,0,0),P256L10279S0O0.box),((256,10279,1,0),P256L10279S1O0.box),((256,10279,2,0),P256L10279S2O0.box),((256,10279,4,0),P256L10279S4O0.box),((256,10279,5,0),P256L10279S5O0.box),((256,10279,6,0),P256L10279S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L10258S12O0 : source (256,10258,12,0) = some P256L10258S12O0.box := by decide +kernel
theorem sourceP256L10258S13O0 : source (256,10258,13,0) = some P256L10258S13O0.box := by decide +kernel
theorem sourceP256L10258S14O0 : source (256,10258,14,0) = some P256L10258S14O0.box := by decide +kernel
theorem sourceP256L10258S15O0 : source (256,10258,15,0) = some P256L10258S15O0.box := by decide +kernel
theorem sourceP256L10258S16O0 : source (256,10258,16,0) = some P256L10258S16O0.box := by decide +kernel
theorem sourceP256L10258S17O0 : source (256,10258,17,0) = some P256L10258S17O0.box := by decide +kernel
theorem sourceP256L10258S18O0 : source (256,10258,18,0) = some P256L10258S18O0.box := by decide +kernel
theorem sourceP256L10258S19O0 : source (256,10258,19,0) = some P256L10258S19O0.box := by decide +kernel
theorem sourceP256L10258S22O0 : source (256,10258,22,0) = some P256L10258S22O0.box := by decide +kernel
theorem sourceP256L10258S23O0 : source (256,10258,23,0) = some P256L10258S23O0.box := by decide +kernel
theorem sourceP256L10279S0O0 : source (256,10279,0,0) = some P256L10279S0O0.box := by decide +kernel
theorem sourceP256L10279S1O0 : source (256,10279,1,0) = some P256L10279S1O0.box := by decide +kernel
theorem sourceP256L10279S2O0 : source (256,10279,2,0) = some P256L10279S2O0.box := by decide +kernel
theorem sourceP256L10279S4O0 : source (256,10279,4,0) = some P256L10279S4O0.box := by decide +kernel
theorem sourceP256L10279S5O0 : source (256,10279,5,0) = some P256L10279S5O0.box := by decide +kernel
theorem sourceP256L10279S6O0 : source (256,10279,6,0) = some P256L10279S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,10258,12,0) ∨ k = (256,10258,13,0) ∨ k = (256,10258,14,0) ∨ k = (256,10258,15,0) ∨ k = (256,10258,16,0) ∨ k = (256,10258,17,0) ∨ k = (256,10258,18,0) ∨ k = (256,10258,19,0) ∨ k = (256,10258,22,0) ∨ k = (256,10258,23,0) ∨ k = (256,10279,0,0) ∨ k = (256,10279,1,0) ∨ k = (256,10279,2,0) ∨ k = (256,10279,4,0) ∨ k = (256,10279,5,0) ∨ k = (256,10279,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L10258S12O0.box = b := Option.some.inj (sourceP256L10258S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0029.rowP256L10258S12O0 p w inside
  · subst k
    have same : P256L10258S13O0.box = b := Option.some.inj (sourceP256L10258S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0029.rowP256L10258S13O0 p w inside
  · subst k
    have same : P256L10258S14O0.box = b := Option.some.inj (sourceP256L10258S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0029.rowP256L10258S14O0 p w inside
  · subst k
    have same : P256L10258S15O0.box = b := Option.some.inj (sourceP256L10258S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0029.rowP256L10258S15O0 p w inside
  · subst k
    have same : P256L10258S16O0.box = b := Option.some.inj (sourceP256L10258S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0029.rowP256L10258S16O0 p w inside
  · subst k
    have same : P256L10258S17O0.box = b := Option.some.inj (sourceP256L10258S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0029.rowP256L10258S17O0 p w inside
  · subst k
    have same : P256L10258S18O0.box = b := Option.some.inj (sourceP256L10258S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0029.rowP256L10258S18O0 p w inside
  · subst k
    have same : P256L10258S19O0.box = b := Option.some.inj (sourceP256L10258S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0029.rowP256L10258S19O0 p w inside
  · subst k
    have same : P256L10258S22O0.box = b := Option.some.inj (sourceP256L10258S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0029.rowP256L10258S22O0 p w inside
  · subst k
    have same : P256L10258S23O0.box = b := Option.some.inj (sourceP256L10258S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0029.rowP256L10258S23O0 p w inside
  · subst k
    have same : P256L10279S0O0.box = b := Option.some.inj (sourceP256L10279S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0029.rowP256L10279S0O0 p w inside
  · subst k
    have same : P256L10279S1O0.box = b := Option.some.inj (sourceP256L10279S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0029.rowP256L10279S1O0 p w inside
  · subst k
    have same : P256L10279S2O0.box = b := Option.some.inj (sourceP256L10279S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0029.rowP256L10279S2O0 p w inside
  · subst k
    have same : P256L10279S4O0.box = b := Option.some.inj (sourceP256L10279S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0029.rowP256L10279S4O0 p w inside
  · subst k
    have same : P256L10279S5O0.box = b := Option.some.inj (sourceP256L10279S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0029.rowP256L10279S5O0 p w inside
  · subst k
    have same : P256L10279S6O0.box = b := Option.some.inj (sourceP256L10279S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0029.rowP256L10279S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0029
