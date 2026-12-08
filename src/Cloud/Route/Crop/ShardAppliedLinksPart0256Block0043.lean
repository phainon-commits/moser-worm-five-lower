import Cloud.Route.Crop.AppliedLinksPart0256Block0043
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0043
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,13081,17,0),P256L13081S17O0.box),((256,13081,18,0),P256L13081S18O0.box),((256,13081,19,0),P256L13081S19O0.box),((256,13082,0,0),P256L13082S0O0.box),((256,13082,1,0),P256L13082S1O0.box),((256,13082,3,0),P256L13082S3O0.box),((256,13082,5,0),P256L13082S5O0.box),((256,13082,6,0),P256L13082S6O0.box),((256,13082,9,0),P256L13082S9O0.box),((256,13082,10,0),P256L13082S10O0.box),((256,13082,11,0),P256L13082S11O0.box),((256,13082,12,0),P256L13082S12O0.box),((256,13082,13,0),P256L13082S13O0.box),((256,13082,15,0),P256L13082S15O0.box),((256,13082,16,0),P256L13082S16O0.box),((256,13085,0,0),P256L13085S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L13081S17O0 : source (256,13081,17,0) = some P256L13081S17O0.box := by decide +kernel
theorem sourceP256L13081S18O0 : source (256,13081,18,0) = some P256L13081S18O0.box := by decide +kernel
theorem sourceP256L13081S19O0 : source (256,13081,19,0) = some P256L13081S19O0.box := by decide +kernel
theorem sourceP256L13082S0O0 : source (256,13082,0,0) = some P256L13082S0O0.box := by decide +kernel
theorem sourceP256L13082S1O0 : source (256,13082,1,0) = some P256L13082S1O0.box := by decide +kernel
theorem sourceP256L13082S3O0 : source (256,13082,3,0) = some P256L13082S3O0.box := by decide +kernel
theorem sourceP256L13082S5O0 : source (256,13082,5,0) = some P256L13082S5O0.box := by decide +kernel
theorem sourceP256L13082S6O0 : source (256,13082,6,0) = some P256L13082S6O0.box := by decide +kernel
theorem sourceP256L13082S9O0 : source (256,13082,9,0) = some P256L13082S9O0.box := by decide +kernel
theorem sourceP256L13082S10O0 : source (256,13082,10,0) = some P256L13082S10O0.box := by decide +kernel
theorem sourceP256L13082S11O0 : source (256,13082,11,0) = some P256L13082S11O0.box := by decide +kernel
theorem sourceP256L13082S12O0 : source (256,13082,12,0) = some P256L13082S12O0.box := by decide +kernel
theorem sourceP256L13082S13O0 : source (256,13082,13,0) = some P256L13082S13O0.box := by decide +kernel
theorem sourceP256L13082S15O0 : source (256,13082,15,0) = some P256L13082S15O0.box := by decide +kernel
theorem sourceP256L13082S16O0 : source (256,13082,16,0) = some P256L13082S16O0.box := by decide +kernel
theorem sourceP256L13085S0O0 : source (256,13085,0,0) = some P256L13085S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,13081,17,0) ∨ k = (256,13081,18,0) ∨ k = (256,13081,19,0) ∨ k = (256,13082,0,0) ∨ k = (256,13082,1,0) ∨ k = (256,13082,3,0) ∨ k = (256,13082,5,0) ∨ k = (256,13082,6,0) ∨ k = (256,13082,9,0) ∨ k = (256,13082,10,0) ∨ k = (256,13082,11,0) ∨ k = (256,13082,12,0) ∨ k = (256,13082,13,0) ∨ k = (256,13082,15,0) ∨ k = (256,13082,16,0) ∨ k = (256,13085,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L13081S17O0.box = b := Option.some.inj (sourceP256L13081S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0043.rowP256L13081S17O0 p w inside
  · subst k
    have same : P256L13081S18O0.box = b := Option.some.inj (sourceP256L13081S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0043.rowP256L13081S18O0 p w inside
  · subst k
    have same : P256L13081S19O0.box = b := Option.some.inj (sourceP256L13081S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0043.rowP256L13081S19O0 p w inside
  · subst k
    have same : P256L13082S0O0.box = b := Option.some.inj (sourceP256L13082S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0043.rowP256L13082S0O0 p w inside
  · subst k
    have same : P256L13082S1O0.box = b := Option.some.inj (sourceP256L13082S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0043.rowP256L13082S1O0 p w inside
  · subst k
    have same : P256L13082S3O0.box = b := Option.some.inj (sourceP256L13082S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0043.rowP256L13082S3O0 p w inside
  · subst k
    have same : P256L13082S5O0.box = b := Option.some.inj (sourceP256L13082S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0043.rowP256L13082S5O0 p w inside
  · subst k
    have same : P256L13082S6O0.box = b := Option.some.inj (sourceP256L13082S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0043.rowP256L13082S6O0 p w inside
  · subst k
    have same : P256L13082S9O0.box = b := Option.some.inj (sourceP256L13082S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0043.rowP256L13082S9O0 p w inside
  · subst k
    have same : P256L13082S10O0.box = b := Option.some.inj (sourceP256L13082S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0043.rowP256L13082S10O0 p w inside
  · subst k
    have same : P256L13082S11O0.box = b := Option.some.inj (sourceP256L13082S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0043.rowP256L13082S11O0 p w inside
  · subst k
    have same : P256L13082S12O0.box = b := Option.some.inj (sourceP256L13082S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0043.rowP256L13082S12O0 p w inside
  · subst k
    have same : P256L13082S13O0.box = b := Option.some.inj (sourceP256L13082S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0043.rowP256L13082S13O0 p w inside
  · subst k
    have same : P256L13082S15O0.box = b := Option.some.inj (sourceP256L13082S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0043.rowP256L13082S15O0 p w inside
  · subst k
    have same : P256L13082S16O0.box = b := Option.some.inj (sourceP256L13082S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0043.rowP256L13082S16O0 p w inside
  · subst k
    have same : P256L13085S0O0.box = b := Option.some.inj (sourceP256L13085S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0043.rowP256L13085S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0043
