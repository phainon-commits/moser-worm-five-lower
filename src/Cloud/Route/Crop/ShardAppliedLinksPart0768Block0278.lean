import Cloud.Route.Crop.AppliedLinksPart0768Block0278
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0278
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,35288,1,0),P768L35288S1O0.box),((768,35289,3,0),P768L35289S3O0.box),((768,35289,9,0),P768L35289S9O0.box),((768,35289,10,0),P768L35289S10O0.box),((768,35291,3,0),P768L35291S3O0.box),((768,35291,4,0),P768L35291S4O0.box),((768,35291,5,0),P768L35291S5O0.box),((768,35291,6,0),P768L35291S6O0.box),((768,35291,15,0),P768L35291S15O0.box),((768,35291,16,0),P768L35291S16O0.box),((768,35291,17,0),P768L35291S17O0.box),((768,35291,18,0),P768L35291S18O0.box),((768,35320,15,0),P768L35320S15O0.box),((768,35320,16,0),P768L35320S16O0.box),((768,35321,0,0),P768L35321S0O0.box),((768,35321,1,0),P768L35321S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L35288S1O0 : source (768,35288,1,0) = some P768L35288S1O0.box := by decide +kernel
theorem sourceP768L35289S3O0 : source (768,35289,3,0) = some P768L35289S3O0.box := by decide +kernel
theorem sourceP768L35289S9O0 : source (768,35289,9,0) = some P768L35289S9O0.box := by decide +kernel
theorem sourceP768L35289S10O0 : source (768,35289,10,0) = some P768L35289S10O0.box := by decide +kernel
theorem sourceP768L35291S3O0 : source (768,35291,3,0) = some P768L35291S3O0.box := by decide +kernel
theorem sourceP768L35291S4O0 : source (768,35291,4,0) = some P768L35291S4O0.box := by decide +kernel
theorem sourceP768L35291S5O0 : source (768,35291,5,0) = some P768L35291S5O0.box := by decide +kernel
theorem sourceP768L35291S6O0 : source (768,35291,6,0) = some P768L35291S6O0.box := by decide +kernel
theorem sourceP768L35291S15O0 : source (768,35291,15,0) = some P768L35291S15O0.box := by decide +kernel
theorem sourceP768L35291S16O0 : source (768,35291,16,0) = some P768L35291S16O0.box := by decide +kernel
theorem sourceP768L35291S17O0 : source (768,35291,17,0) = some P768L35291S17O0.box := by decide +kernel
theorem sourceP768L35291S18O0 : source (768,35291,18,0) = some P768L35291S18O0.box := by decide +kernel
theorem sourceP768L35320S15O0 : source (768,35320,15,0) = some P768L35320S15O0.box := by decide +kernel
theorem sourceP768L35320S16O0 : source (768,35320,16,0) = some P768L35320S16O0.box := by decide +kernel
theorem sourceP768L35321S0O0 : source (768,35321,0,0) = some P768L35321S0O0.box := by decide +kernel
theorem sourceP768L35321S1O0 : source (768,35321,1,0) = some P768L35321S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,35288,1,0) ∨ k = (768,35289,3,0) ∨ k = (768,35289,9,0) ∨ k = (768,35289,10,0) ∨ k = (768,35291,3,0) ∨ k = (768,35291,4,0) ∨ k = (768,35291,5,0) ∨ k = (768,35291,6,0) ∨ k = (768,35291,15,0) ∨ k = (768,35291,16,0) ∨ k = (768,35291,17,0) ∨ k = (768,35291,18,0) ∨ k = (768,35320,15,0) ∨ k = (768,35320,16,0) ∨ k = (768,35321,0,0) ∨ k = (768,35321,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L35288S1O0.box = b := Option.some.inj (sourceP768L35288S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0278.rowP768L35288S1O0 p w inside
  · subst k
    have same : P768L35289S3O0.box = b := Option.some.inj (sourceP768L35289S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0278.rowP768L35289S3O0 p w inside
  · subst k
    have same : P768L35289S9O0.box = b := Option.some.inj (sourceP768L35289S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0278.rowP768L35289S9O0 p w inside
  · subst k
    have same : P768L35289S10O0.box = b := Option.some.inj (sourceP768L35289S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0278.rowP768L35289S10O0 p w inside
  · subst k
    have same : P768L35291S3O0.box = b := Option.some.inj (sourceP768L35291S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0278.rowP768L35291S3O0 p w inside
  · subst k
    have same : P768L35291S4O0.box = b := Option.some.inj (sourceP768L35291S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0278.rowP768L35291S4O0 p w inside
  · subst k
    have same : P768L35291S5O0.box = b := Option.some.inj (sourceP768L35291S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0278.rowP768L35291S5O0 p w inside
  · subst k
    have same : P768L35291S6O0.box = b := Option.some.inj (sourceP768L35291S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0278.rowP768L35291S6O0 p w inside
  · subst k
    have same : P768L35291S15O0.box = b := Option.some.inj (sourceP768L35291S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0278.rowP768L35291S15O0 p w inside
  · subst k
    have same : P768L35291S16O0.box = b := Option.some.inj (sourceP768L35291S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0278.rowP768L35291S16O0 p w inside
  · subst k
    have same : P768L35291S17O0.box = b := Option.some.inj (sourceP768L35291S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0278.rowP768L35291S17O0 p w inside
  · subst k
    have same : P768L35291S18O0.box = b := Option.some.inj (sourceP768L35291S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0278.rowP768L35291S18O0 p w inside
  · subst k
    have same : P768L35320S15O0.box = b := Option.some.inj (sourceP768L35320S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0278.rowP768L35320S15O0 p w inside
  · subst k
    have same : P768L35320S16O0.box = b := Option.some.inj (sourceP768L35320S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0278.rowP768L35320S16O0 p w inside
  · subst k
    have same : P768L35321S0O0.box = b := Option.some.inj (sourceP768L35321S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0278.rowP768L35321S0O0 p w inside
  · subst k
    have same : P768L35321S1O0.box = b := Option.some.inj (sourceP768L35321S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0278.rowP768L35321S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0278
