import Cloud.Route.Crop.AppliedLinksPart0256Block0019
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0019
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,8951,10,0),P256L8951S10O0.box),((256,8951,11,0),P256L8951S11O0.box),((256,8951,12,0),P256L8951S12O0.box),((256,8951,13,0),P256L8951S13O0.box),((256,8951,14,0),P256L8951S14O0.box),((256,8951,15,0),P256L8951S15O0.box),((256,8951,17,0),P256L8951S17O0.box),((256,8951,18,0),P256L8951S18O0.box),((256,8951,19,0),P256L8951S19O0.box),((256,8951,20,0),P256L8951S20O0.box),((256,8967,0,0),P256L8967S0O0.box),((256,8967,1,0),P256L8967S1O0.box),((256,8967,5,0),P256L8967S5O0.box),((256,8967,7,0),P256L8967S7O0.box),((256,8967,8,0),P256L8967S8O0.box),((256,8967,10,0),P256L8967S10O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L8951S10O0 : source (256,8951,10,0) = some P256L8951S10O0.box := by decide +kernel
theorem sourceP256L8951S11O0 : source (256,8951,11,0) = some P256L8951S11O0.box := by decide +kernel
theorem sourceP256L8951S12O0 : source (256,8951,12,0) = some P256L8951S12O0.box := by decide +kernel
theorem sourceP256L8951S13O0 : source (256,8951,13,0) = some P256L8951S13O0.box := by decide +kernel
theorem sourceP256L8951S14O0 : source (256,8951,14,0) = some P256L8951S14O0.box := by decide +kernel
theorem sourceP256L8951S15O0 : source (256,8951,15,0) = some P256L8951S15O0.box := by decide +kernel
theorem sourceP256L8951S17O0 : source (256,8951,17,0) = some P256L8951S17O0.box := by decide +kernel
theorem sourceP256L8951S18O0 : source (256,8951,18,0) = some P256L8951S18O0.box := by decide +kernel
theorem sourceP256L8951S19O0 : source (256,8951,19,0) = some P256L8951S19O0.box := by decide +kernel
theorem sourceP256L8951S20O0 : source (256,8951,20,0) = some P256L8951S20O0.box := by decide +kernel
theorem sourceP256L8967S0O0 : source (256,8967,0,0) = some P256L8967S0O0.box := by decide +kernel
theorem sourceP256L8967S1O0 : source (256,8967,1,0) = some P256L8967S1O0.box := by decide +kernel
theorem sourceP256L8967S5O0 : source (256,8967,5,0) = some P256L8967S5O0.box := by decide +kernel
theorem sourceP256L8967S7O0 : source (256,8967,7,0) = some P256L8967S7O0.box := by decide +kernel
theorem sourceP256L8967S8O0 : source (256,8967,8,0) = some P256L8967S8O0.box := by decide +kernel
theorem sourceP256L8967S10O0 : source (256,8967,10,0) = some P256L8967S10O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,8951,10,0) ∨ k = (256,8951,11,0) ∨ k = (256,8951,12,0) ∨ k = (256,8951,13,0) ∨ k = (256,8951,14,0) ∨ k = (256,8951,15,0) ∨ k = (256,8951,17,0) ∨ k = (256,8951,18,0) ∨ k = (256,8951,19,0) ∨ k = (256,8951,20,0) ∨ k = (256,8967,0,0) ∨ k = (256,8967,1,0) ∨ k = (256,8967,5,0) ∨ k = (256,8967,7,0) ∨ k = (256,8967,8,0) ∨ k = (256,8967,10,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L8951S10O0.box = b := Option.some.inj (sourceP256L8951S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0019.rowP256L8951S10O0 p w inside
  · subst k
    have same : P256L8951S11O0.box = b := Option.some.inj (sourceP256L8951S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0019.rowP256L8951S11O0 p w inside
  · subst k
    have same : P256L8951S12O0.box = b := Option.some.inj (sourceP256L8951S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0019.rowP256L8951S12O0 p w inside
  · subst k
    have same : P256L8951S13O0.box = b := Option.some.inj (sourceP256L8951S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0019.rowP256L8951S13O0 p w inside
  · subst k
    have same : P256L8951S14O0.box = b := Option.some.inj (sourceP256L8951S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0019.rowP256L8951S14O0 p w inside
  · subst k
    have same : P256L8951S15O0.box = b := Option.some.inj (sourceP256L8951S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0019.rowP256L8951S15O0 p w inside
  · subst k
    have same : P256L8951S17O0.box = b := Option.some.inj (sourceP256L8951S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0019.rowP256L8951S17O0 p w inside
  · subst k
    have same : P256L8951S18O0.box = b := Option.some.inj (sourceP256L8951S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0019.rowP256L8951S18O0 p w inside
  · subst k
    have same : P256L8951S19O0.box = b := Option.some.inj (sourceP256L8951S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0019.rowP256L8951S19O0 p w inside
  · subst k
    have same : P256L8951S20O0.box = b := Option.some.inj (sourceP256L8951S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0019.rowP256L8951S20O0 p w inside
  · subst k
    have same : P256L8967S0O0.box = b := Option.some.inj (sourceP256L8967S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0019.rowP256L8967S0O0 p w inside
  · subst k
    have same : P256L8967S1O0.box = b := Option.some.inj (sourceP256L8967S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0019.rowP256L8967S1O0 p w inside
  · subst k
    have same : P256L8967S5O0.box = b := Option.some.inj (sourceP256L8967S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0019.rowP256L8967S5O0 p w inside
  · subst k
    have same : P256L8967S7O0.box = b := Option.some.inj (sourceP256L8967S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0019.rowP256L8967S7O0 p w inside
  · subst k
    have same : P256L8967S8O0.box = b := Option.some.inj (sourceP256L8967S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0019.rowP256L8967S8O0 p w inside
  · subst k
    have same : P256L8967S10O0.box = b := Option.some.inj (sourceP256L8967S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0019.rowP256L8967S10O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0019
