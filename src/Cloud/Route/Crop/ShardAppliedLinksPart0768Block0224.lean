import Cloud.Route.Crop.AppliedLinksPart0768Block0224
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0224
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,30353,1,0),P768L30353S1O0.box),((768,30354,2,0),P768L30354S2O0.box),((768,30354,3,0),P768L30354S3O0.box),((768,30357,2,0),P768L30357S2O0.box),((768,30357,3,0),P768L30357S3O0.box),((768,30361,2,0),P768L30361S2O0.box),((768,30361,7,0),P768L30361S7O0.box),((768,30361,11,0),P768L30361S11O0.box),((768,30361,15,0),P768L30361S15O0.box),((768,30362,2,0),P768L30362S2O0.box),((768,30365,1,0),P768L30365S1O0.box),((768,30365,2,0),P768L30365S2O0.box),((768,30365,7,0),P768L30365S7O0.box),((768,30368,1,0),P768L30368S1O0.box),((768,30376,2,0),P768L30376S2O0.box),((768,30376,4,0),P768L30376S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L30353S1O0 : source (768,30353,1,0) = some P768L30353S1O0.box := by decide +kernel
theorem sourceP768L30354S2O0 : source (768,30354,2,0) = some P768L30354S2O0.box := by decide +kernel
theorem sourceP768L30354S3O0 : source (768,30354,3,0) = some P768L30354S3O0.box := by decide +kernel
theorem sourceP768L30357S2O0 : source (768,30357,2,0) = some P768L30357S2O0.box := by decide +kernel
theorem sourceP768L30357S3O0 : source (768,30357,3,0) = some P768L30357S3O0.box := by decide +kernel
theorem sourceP768L30361S2O0 : source (768,30361,2,0) = some P768L30361S2O0.box := by decide +kernel
theorem sourceP768L30361S7O0 : source (768,30361,7,0) = some P768L30361S7O0.box := by decide +kernel
theorem sourceP768L30361S11O0 : source (768,30361,11,0) = some P768L30361S11O0.box := by decide +kernel
theorem sourceP768L30361S15O0 : source (768,30361,15,0) = some P768L30361S15O0.box := by decide +kernel
theorem sourceP768L30362S2O0 : source (768,30362,2,0) = some P768L30362S2O0.box := by decide +kernel
theorem sourceP768L30365S1O0 : source (768,30365,1,0) = some P768L30365S1O0.box := by decide +kernel
theorem sourceP768L30365S2O0 : source (768,30365,2,0) = some P768L30365S2O0.box := by decide +kernel
theorem sourceP768L30365S7O0 : source (768,30365,7,0) = some P768L30365S7O0.box := by decide +kernel
theorem sourceP768L30368S1O0 : source (768,30368,1,0) = some P768L30368S1O0.box := by decide +kernel
theorem sourceP768L30376S2O0 : source (768,30376,2,0) = some P768L30376S2O0.box := by decide +kernel
theorem sourceP768L30376S4O0 : source (768,30376,4,0) = some P768L30376S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,30353,1,0) ∨ k = (768,30354,2,0) ∨ k = (768,30354,3,0) ∨ k = (768,30357,2,0) ∨ k = (768,30357,3,0) ∨ k = (768,30361,2,0) ∨ k = (768,30361,7,0) ∨ k = (768,30361,11,0) ∨ k = (768,30361,15,0) ∨ k = (768,30362,2,0) ∨ k = (768,30365,1,0) ∨ k = (768,30365,2,0) ∨ k = (768,30365,7,0) ∨ k = (768,30368,1,0) ∨ k = (768,30376,2,0) ∨ k = (768,30376,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L30353S1O0.box = b := Option.some.inj (sourceP768L30353S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0224.rowP768L30353S1O0 p w inside
  · subst k
    have same : P768L30354S2O0.box = b := Option.some.inj (sourceP768L30354S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0224.rowP768L30354S2O0 p w inside
  · subst k
    have same : P768L30354S3O0.box = b := Option.some.inj (sourceP768L30354S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0224.rowP768L30354S3O0 p w inside
  · subst k
    have same : P768L30357S2O0.box = b := Option.some.inj (sourceP768L30357S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0224.rowP768L30357S2O0 p w inside
  · subst k
    have same : P768L30357S3O0.box = b := Option.some.inj (sourceP768L30357S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0224.rowP768L30357S3O0 p w inside
  · subst k
    have same : P768L30361S2O0.box = b := Option.some.inj (sourceP768L30361S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0224.rowP768L30361S2O0 p w inside
  · subst k
    have same : P768L30361S7O0.box = b := Option.some.inj (sourceP768L30361S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0224.rowP768L30361S7O0 p w inside
  · subst k
    have same : P768L30361S11O0.box = b := Option.some.inj (sourceP768L30361S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0224.rowP768L30361S11O0 p w inside
  · subst k
    have same : P768L30361S15O0.box = b := Option.some.inj (sourceP768L30361S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0224.rowP768L30361S15O0 p w inside
  · subst k
    have same : P768L30362S2O0.box = b := Option.some.inj (sourceP768L30362S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0224.rowP768L30362S2O0 p w inside
  · subst k
    have same : P768L30365S1O0.box = b := Option.some.inj (sourceP768L30365S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0224.rowP768L30365S1O0 p w inside
  · subst k
    have same : P768L30365S2O0.box = b := Option.some.inj (sourceP768L30365S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0224.rowP768L30365S2O0 p w inside
  · subst k
    have same : P768L30365S7O0.box = b := Option.some.inj (sourceP768L30365S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0224.rowP768L30365S7O0 p w inside
  · subst k
    have same : P768L30368S1O0.box = b := Option.some.inj (sourceP768L30368S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0224.rowP768L30368S1O0 p w inside
  · subst k
    have same : P768L30376S2O0.box = b := Option.some.inj (sourceP768L30376S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0224.rowP768L30376S2O0 p w inside
  · subst k
    have same : P768L30376S4O0.box = b := Option.some.inj (sourceP768L30376S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0224.rowP768L30376S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0224
