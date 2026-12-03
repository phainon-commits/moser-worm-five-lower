import Cloud.Route.Crop.AppliedLinksPart0768Block0232
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0232
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,30535,1,0),P768L30535S1O0.box),((768,30535,3,0),P768L30535S3O0.box),((768,30535,4,0),P768L30535S4O0.box),((768,30535,5,0),P768L30535S5O0.box),((768,30548,10,0),P768L30548S10O0.box),((768,30548,13,0),P768L30548S13O0.box),((768,30549,7,0),P768L30549S7O0.box),((768,30549,11,0),P768L30549S11O0.box),((768,30549,19,0),P768L30549S19O0.box),((768,30549,20,0),P768L30549S20O0.box),((768,30549,25,0),P768L30549S25O0.box),((768,30550,8,0),P768L30550S8O0.box),((768,30551,11,0),P768L30551S11O0.box),((768,30551,13,0),P768L30551S13O0.box),((768,30552,10,0),P768L30552S10O0.box),((768,30552,25,0),P768L30552S25O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L30535S1O0 : source (768,30535,1,0) = some P768L30535S1O0.box := by decide +kernel
theorem sourceP768L30535S3O0 : source (768,30535,3,0) = some P768L30535S3O0.box := by decide +kernel
theorem sourceP768L30535S4O0 : source (768,30535,4,0) = some P768L30535S4O0.box := by decide +kernel
theorem sourceP768L30535S5O0 : source (768,30535,5,0) = some P768L30535S5O0.box := by decide +kernel
theorem sourceP768L30548S10O0 : source (768,30548,10,0) = some P768L30548S10O0.box := by decide +kernel
theorem sourceP768L30548S13O0 : source (768,30548,13,0) = some P768L30548S13O0.box := by decide +kernel
theorem sourceP768L30549S7O0 : source (768,30549,7,0) = some P768L30549S7O0.box := by decide +kernel
theorem sourceP768L30549S11O0 : source (768,30549,11,0) = some P768L30549S11O0.box := by decide +kernel
theorem sourceP768L30549S19O0 : source (768,30549,19,0) = some P768L30549S19O0.box := by decide +kernel
theorem sourceP768L30549S20O0 : source (768,30549,20,0) = some P768L30549S20O0.box := by decide +kernel
theorem sourceP768L30549S25O0 : source (768,30549,25,0) = some P768L30549S25O0.box := by decide +kernel
theorem sourceP768L30550S8O0 : source (768,30550,8,0) = some P768L30550S8O0.box := by decide +kernel
theorem sourceP768L30551S11O0 : source (768,30551,11,0) = some P768L30551S11O0.box := by decide +kernel
theorem sourceP768L30551S13O0 : source (768,30551,13,0) = some P768L30551S13O0.box := by decide +kernel
theorem sourceP768L30552S10O0 : source (768,30552,10,0) = some P768L30552S10O0.box := by decide +kernel
theorem sourceP768L30552S25O0 : source (768,30552,25,0) = some P768L30552S25O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,30535,1,0) ∨ k = (768,30535,3,0) ∨ k = (768,30535,4,0) ∨ k = (768,30535,5,0) ∨ k = (768,30548,10,0) ∨ k = (768,30548,13,0) ∨ k = (768,30549,7,0) ∨ k = (768,30549,11,0) ∨ k = (768,30549,19,0) ∨ k = (768,30549,20,0) ∨ k = (768,30549,25,0) ∨ k = (768,30550,8,0) ∨ k = (768,30551,11,0) ∨ k = (768,30551,13,0) ∨ k = (768,30552,10,0) ∨ k = (768,30552,25,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L30535S1O0.box = b := Option.some.inj (sourceP768L30535S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0232.rowP768L30535S1O0 p w inside
  · subst k
    have same : P768L30535S3O0.box = b := Option.some.inj (sourceP768L30535S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0232.rowP768L30535S3O0 p w inside
  · subst k
    have same : P768L30535S4O0.box = b := Option.some.inj (sourceP768L30535S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0232.rowP768L30535S4O0 p w inside
  · subst k
    have same : P768L30535S5O0.box = b := Option.some.inj (sourceP768L30535S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0232.rowP768L30535S5O0 p w inside
  · subst k
    have same : P768L30548S10O0.box = b := Option.some.inj (sourceP768L30548S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0232.rowP768L30548S10O0 p w inside
  · subst k
    have same : P768L30548S13O0.box = b := Option.some.inj (sourceP768L30548S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0232.rowP768L30548S13O0 p w inside
  · subst k
    have same : P768L30549S7O0.box = b := Option.some.inj (sourceP768L30549S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0232.rowP768L30549S7O0 p w inside
  · subst k
    have same : P768L30549S11O0.box = b := Option.some.inj (sourceP768L30549S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0232.rowP768L30549S11O0 p w inside
  · subst k
    have same : P768L30549S19O0.box = b := Option.some.inj (sourceP768L30549S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0232.rowP768L30549S19O0 p w inside
  · subst k
    have same : P768L30549S20O0.box = b := Option.some.inj (sourceP768L30549S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0232.rowP768L30549S20O0 p w inside
  · subst k
    have same : P768L30549S25O0.box = b := Option.some.inj (sourceP768L30549S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0232.rowP768L30549S25O0 p w inside
  · subst k
    have same : P768L30550S8O0.box = b := Option.some.inj (sourceP768L30550S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0232.rowP768L30550S8O0 p w inside
  · subst k
    have same : P768L30551S11O0.box = b := Option.some.inj (sourceP768L30551S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0232.rowP768L30551S11O0 p w inside
  · subst k
    have same : P768L30551S13O0.box = b := Option.some.inj (sourceP768L30551S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0232.rowP768L30551S13O0 p w inside
  · subst k
    have same : P768L30552S10O0.box = b := Option.some.inj (sourceP768L30552S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0232.rowP768L30552S10O0 p w inside
  · subst k
    have same : P768L30552S25O0.box = b := Option.some.inj (sourceP768L30552S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0232.rowP768L30552S25O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0232
