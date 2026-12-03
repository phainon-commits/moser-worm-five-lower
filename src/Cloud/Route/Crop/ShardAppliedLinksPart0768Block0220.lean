import Cloud.Route.Crop.AppliedLinksPart0768Block0220
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0220
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,30243,25,0),P768L30243S25O0.box),((768,30243,27,0),P768L30243S27O0.box),((768,30244,9,0),P768L30244S9O0.box),((768,30244,10,0),P768L30244S10O0.box),((768,30244,11,0),P768L30244S11O0.box),((768,30244,12,0),P768L30244S12O0.box),((768,30244,13,0),P768L30244S13O0.box),((768,30244,14,0),P768L30244S14O0.box),((768,30257,6,0),P768L30257S6O0.box),((768,30257,10,0),P768L30257S10O0.box),((768,30257,11,0),P768L30257S11O0.box),((768,30257,12,0),P768L30257S12O0.box),((768,30257,13,0),P768L30257S13O0.box),((768,30261,0,0),P768L30261S0O0.box),((768,30261,2,0),P768L30261S2O0.box),((768,30261,3,0),P768L30261S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L30243S25O0 : source (768,30243,25,0) = some P768L30243S25O0.box := by decide +kernel
theorem sourceP768L30243S27O0 : source (768,30243,27,0) = some P768L30243S27O0.box := by decide +kernel
theorem sourceP768L30244S9O0 : source (768,30244,9,0) = some P768L30244S9O0.box := by decide +kernel
theorem sourceP768L30244S10O0 : source (768,30244,10,0) = some P768L30244S10O0.box := by decide +kernel
theorem sourceP768L30244S11O0 : source (768,30244,11,0) = some P768L30244S11O0.box := by decide +kernel
theorem sourceP768L30244S12O0 : source (768,30244,12,0) = some P768L30244S12O0.box := by decide +kernel
theorem sourceP768L30244S13O0 : source (768,30244,13,0) = some P768L30244S13O0.box := by decide +kernel
theorem sourceP768L30244S14O0 : source (768,30244,14,0) = some P768L30244S14O0.box := by decide +kernel
theorem sourceP768L30257S6O0 : source (768,30257,6,0) = some P768L30257S6O0.box := by decide +kernel
theorem sourceP768L30257S10O0 : source (768,30257,10,0) = some P768L30257S10O0.box := by decide +kernel
theorem sourceP768L30257S11O0 : source (768,30257,11,0) = some P768L30257S11O0.box := by decide +kernel
theorem sourceP768L30257S12O0 : source (768,30257,12,0) = some P768L30257S12O0.box := by decide +kernel
theorem sourceP768L30257S13O0 : source (768,30257,13,0) = some P768L30257S13O0.box := by decide +kernel
theorem sourceP768L30261S0O0 : source (768,30261,0,0) = some P768L30261S0O0.box := by decide +kernel
theorem sourceP768L30261S2O0 : source (768,30261,2,0) = some P768L30261S2O0.box := by decide +kernel
theorem sourceP768L30261S3O0 : source (768,30261,3,0) = some P768L30261S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,30243,25,0) ∨ k = (768,30243,27,0) ∨ k = (768,30244,9,0) ∨ k = (768,30244,10,0) ∨ k = (768,30244,11,0) ∨ k = (768,30244,12,0) ∨ k = (768,30244,13,0) ∨ k = (768,30244,14,0) ∨ k = (768,30257,6,0) ∨ k = (768,30257,10,0) ∨ k = (768,30257,11,0) ∨ k = (768,30257,12,0) ∨ k = (768,30257,13,0) ∨ k = (768,30261,0,0) ∨ k = (768,30261,2,0) ∨ k = (768,30261,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L30243S25O0.box = b := Option.some.inj (sourceP768L30243S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0220.rowP768L30243S25O0 p w inside
  · subst k
    have same : P768L30243S27O0.box = b := Option.some.inj (sourceP768L30243S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0220.rowP768L30243S27O0 p w inside
  · subst k
    have same : P768L30244S9O0.box = b := Option.some.inj (sourceP768L30244S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0220.rowP768L30244S9O0 p w inside
  · subst k
    have same : P768L30244S10O0.box = b := Option.some.inj (sourceP768L30244S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0220.rowP768L30244S10O0 p w inside
  · subst k
    have same : P768L30244S11O0.box = b := Option.some.inj (sourceP768L30244S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0220.rowP768L30244S11O0 p w inside
  · subst k
    have same : P768L30244S12O0.box = b := Option.some.inj (sourceP768L30244S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0220.rowP768L30244S12O0 p w inside
  · subst k
    have same : P768L30244S13O0.box = b := Option.some.inj (sourceP768L30244S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0220.rowP768L30244S13O0 p w inside
  · subst k
    have same : P768L30244S14O0.box = b := Option.some.inj (sourceP768L30244S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0220.rowP768L30244S14O0 p w inside
  · subst k
    have same : P768L30257S6O0.box = b := Option.some.inj (sourceP768L30257S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0220.rowP768L30257S6O0 p w inside
  · subst k
    have same : P768L30257S10O0.box = b := Option.some.inj (sourceP768L30257S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0220.rowP768L30257S10O0 p w inside
  · subst k
    have same : P768L30257S11O0.box = b := Option.some.inj (sourceP768L30257S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0220.rowP768L30257S11O0 p w inside
  · subst k
    have same : P768L30257S12O0.box = b := Option.some.inj (sourceP768L30257S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0220.rowP768L30257S12O0 p w inside
  · subst k
    have same : P768L30257S13O0.box = b := Option.some.inj (sourceP768L30257S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0220.rowP768L30257S13O0 p w inside
  · subst k
    have same : P768L30261S0O0.box = b := Option.some.inj (sourceP768L30261S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0220.rowP768L30261S0O0 p w inside
  · subst k
    have same : P768L30261S2O0.box = b := Option.some.inj (sourceP768L30261S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0220.rowP768L30261S2O0 p w inside
  · subst k
    have same : P768L30261S3O0.box = b := Option.some.inj (sourceP768L30261S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0220.rowP768L30261S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0220
