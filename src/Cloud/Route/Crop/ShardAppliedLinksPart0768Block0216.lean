import Cloud.Route.Crop.AppliedLinksPart0768Block0216
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0216
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,30187,15,0),P768L30187S15O0.box),((768,30187,20,0),P768L30187S20O0.box),((768,30187,21,0),P768L30187S21O0.box),((768,30191,2,0),P768L30191S2O0.box),((768,30191,3,0),P768L30191S3O0.box),((768,30191,9,0),P768L30191S9O0.box),((768,30191,14,0),P768L30191S14O0.box),((768,30191,16,0),P768L30191S16O0.box),((768,30191,17,0),P768L30191S17O0.box),((768,30191,22,0),P768L30191S22O0.box),((768,30191,23,0),P768L30191S23O0.box),((768,30192,3,0),P768L30192S3O0.box),((768,30192,8,0),P768L30192S8O0.box),((768,30192,10,0),P768L30192S10O0.box),((768,30192,11,0),P768L30192S11O0.box),((768,30192,16,0),P768L30192S16O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L30187S15O0 : source (768,30187,15,0) = some P768L30187S15O0.box := by decide +kernel
theorem sourceP768L30187S20O0 : source (768,30187,20,0) = some P768L30187S20O0.box := by decide +kernel
theorem sourceP768L30187S21O0 : source (768,30187,21,0) = some P768L30187S21O0.box := by decide +kernel
theorem sourceP768L30191S2O0 : source (768,30191,2,0) = some P768L30191S2O0.box := by decide +kernel
theorem sourceP768L30191S3O0 : source (768,30191,3,0) = some P768L30191S3O0.box := by decide +kernel
theorem sourceP768L30191S9O0 : source (768,30191,9,0) = some P768L30191S9O0.box := by decide +kernel
theorem sourceP768L30191S14O0 : source (768,30191,14,0) = some P768L30191S14O0.box := by decide +kernel
theorem sourceP768L30191S16O0 : source (768,30191,16,0) = some P768L30191S16O0.box := by decide +kernel
theorem sourceP768L30191S17O0 : source (768,30191,17,0) = some P768L30191S17O0.box := by decide +kernel
theorem sourceP768L30191S22O0 : source (768,30191,22,0) = some P768L30191S22O0.box := by decide +kernel
theorem sourceP768L30191S23O0 : source (768,30191,23,0) = some P768L30191S23O0.box := by decide +kernel
theorem sourceP768L30192S3O0 : source (768,30192,3,0) = some P768L30192S3O0.box := by decide +kernel
theorem sourceP768L30192S8O0 : source (768,30192,8,0) = some P768L30192S8O0.box := by decide +kernel
theorem sourceP768L30192S10O0 : source (768,30192,10,0) = some P768L30192S10O0.box := by decide +kernel
theorem sourceP768L30192S11O0 : source (768,30192,11,0) = some P768L30192S11O0.box := by decide +kernel
theorem sourceP768L30192S16O0 : source (768,30192,16,0) = some P768L30192S16O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,30187,15,0) ∨ k = (768,30187,20,0) ∨ k = (768,30187,21,0) ∨ k = (768,30191,2,0) ∨ k = (768,30191,3,0) ∨ k = (768,30191,9,0) ∨ k = (768,30191,14,0) ∨ k = (768,30191,16,0) ∨ k = (768,30191,17,0) ∨ k = (768,30191,22,0) ∨ k = (768,30191,23,0) ∨ k = (768,30192,3,0) ∨ k = (768,30192,8,0) ∨ k = (768,30192,10,0) ∨ k = (768,30192,11,0) ∨ k = (768,30192,16,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L30187S15O0.box = b := Option.some.inj (sourceP768L30187S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0216.rowP768L30187S15O0 p w inside
  · subst k
    have same : P768L30187S20O0.box = b := Option.some.inj (sourceP768L30187S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0216.rowP768L30187S20O0 p w inside
  · subst k
    have same : P768L30187S21O0.box = b := Option.some.inj (sourceP768L30187S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0216.rowP768L30187S21O0 p w inside
  · subst k
    have same : P768L30191S2O0.box = b := Option.some.inj (sourceP768L30191S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0216.rowP768L30191S2O0 p w inside
  · subst k
    have same : P768L30191S3O0.box = b := Option.some.inj (sourceP768L30191S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0216.rowP768L30191S3O0 p w inside
  · subst k
    have same : P768L30191S9O0.box = b := Option.some.inj (sourceP768L30191S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0216.rowP768L30191S9O0 p w inside
  · subst k
    have same : P768L30191S14O0.box = b := Option.some.inj (sourceP768L30191S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0216.rowP768L30191S14O0 p w inside
  · subst k
    have same : P768L30191S16O0.box = b := Option.some.inj (sourceP768L30191S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0216.rowP768L30191S16O0 p w inside
  · subst k
    have same : P768L30191S17O0.box = b := Option.some.inj (sourceP768L30191S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0216.rowP768L30191S17O0 p w inside
  · subst k
    have same : P768L30191S22O0.box = b := Option.some.inj (sourceP768L30191S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0216.rowP768L30191S22O0 p w inside
  · subst k
    have same : P768L30191S23O0.box = b := Option.some.inj (sourceP768L30191S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0216.rowP768L30191S23O0 p w inside
  · subst k
    have same : P768L30192S3O0.box = b := Option.some.inj (sourceP768L30192S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0216.rowP768L30192S3O0 p w inside
  · subst k
    have same : P768L30192S8O0.box = b := Option.some.inj (sourceP768L30192S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0216.rowP768L30192S8O0 p w inside
  · subst k
    have same : P768L30192S10O0.box = b := Option.some.inj (sourceP768L30192S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0216.rowP768L30192S10O0 p w inside
  · subst k
    have same : P768L30192S11O0.box = b := Option.some.inj (sourceP768L30192S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0216.rowP768L30192S11O0 p w inside
  · subst k
    have same : P768L30192S16O0.box = b := Option.some.inj (sourceP768L30192S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0216.rowP768L30192S16O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0216
