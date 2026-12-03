import Cloud.Route.Crop.AppliedLinksPart0768Block0074
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0074
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,26752,10,0),P768L26752S10O0.box),((768,26753,14,0),P768L26753S14O0.box),((768,26753,15,0),P768L26753S15O0.box),((768,26753,16,0),P768L26753S16O0.box),((768,26753,18,0),P768L26753S18O0.box),((768,26753,19,0),P768L26753S19O0.box),((768,26754,7,0),P768L26754S7O0.box),((768,26754,8,0),P768L26754S8O0.box),((768,26754,10,0),P768L26754S10O0.box),((768,26754,11,0),P768L26754S11O0.box),((768,26754,13,0),P768L26754S13O0.box),((768,26754,14,0),P768L26754S14O0.box),((768,26767,2,0),P768L26767S2O0.box),((768,26767,3,0),P768L26767S3O0.box),((768,26805,2,0),P768L26805S2O0.box),((768,26811,0,0),P768L26811S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L26752S10O0 : source (768,26752,10,0) = some P768L26752S10O0.box := by decide +kernel
theorem sourceP768L26753S14O0 : source (768,26753,14,0) = some P768L26753S14O0.box := by decide +kernel
theorem sourceP768L26753S15O0 : source (768,26753,15,0) = some P768L26753S15O0.box := by decide +kernel
theorem sourceP768L26753S16O0 : source (768,26753,16,0) = some P768L26753S16O0.box := by decide +kernel
theorem sourceP768L26753S18O0 : source (768,26753,18,0) = some P768L26753S18O0.box := by decide +kernel
theorem sourceP768L26753S19O0 : source (768,26753,19,0) = some P768L26753S19O0.box := by decide +kernel
theorem sourceP768L26754S7O0 : source (768,26754,7,0) = some P768L26754S7O0.box := by decide +kernel
theorem sourceP768L26754S8O0 : source (768,26754,8,0) = some P768L26754S8O0.box := by decide +kernel
theorem sourceP768L26754S10O0 : source (768,26754,10,0) = some P768L26754S10O0.box := by decide +kernel
theorem sourceP768L26754S11O0 : source (768,26754,11,0) = some P768L26754S11O0.box := by decide +kernel
theorem sourceP768L26754S13O0 : source (768,26754,13,0) = some P768L26754S13O0.box := by decide +kernel
theorem sourceP768L26754S14O0 : source (768,26754,14,0) = some P768L26754S14O0.box := by decide +kernel
theorem sourceP768L26767S2O0 : source (768,26767,2,0) = some P768L26767S2O0.box := by decide +kernel
theorem sourceP768L26767S3O0 : source (768,26767,3,0) = some P768L26767S3O0.box := by decide +kernel
theorem sourceP768L26805S2O0 : source (768,26805,2,0) = some P768L26805S2O0.box := by decide +kernel
theorem sourceP768L26811S0O0 : source (768,26811,0,0) = some P768L26811S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,26752,10,0) ∨ k = (768,26753,14,0) ∨ k = (768,26753,15,0) ∨ k = (768,26753,16,0) ∨ k = (768,26753,18,0) ∨ k = (768,26753,19,0) ∨ k = (768,26754,7,0) ∨ k = (768,26754,8,0) ∨ k = (768,26754,10,0) ∨ k = (768,26754,11,0) ∨ k = (768,26754,13,0) ∨ k = (768,26754,14,0) ∨ k = (768,26767,2,0) ∨ k = (768,26767,3,0) ∨ k = (768,26805,2,0) ∨ k = (768,26811,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L26752S10O0.box = b := Option.some.inj (sourceP768L26752S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0074.rowP768L26752S10O0 p w inside
  · subst k
    have same : P768L26753S14O0.box = b := Option.some.inj (sourceP768L26753S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0074.rowP768L26753S14O0 p w inside
  · subst k
    have same : P768L26753S15O0.box = b := Option.some.inj (sourceP768L26753S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0074.rowP768L26753S15O0 p w inside
  · subst k
    have same : P768L26753S16O0.box = b := Option.some.inj (sourceP768L26753S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0074.rowP768L26753S16O0 p w inside
  · subst k
    have same : P768L26753S18O0.box = b := Option.some.inj (sourceP768L26753S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0074.rowP768L26753S18O0 p w inside
  · subst k
    have same : P768L26753S19O0.box = b := Option.some.inj (sourceP768L26753S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0074.rowP768L26753S19O0 p w inside
  · subst k
    have same : P768L26754S7O0.box = b := Option.some.inj (sourceP768L26754S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0074.rowP768L26754S7O0 p w inside
  · subst k
    have same : P768L26754S8O0.box = b := Option.some.inj (sourceP768L26754S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0074.rowP768L26754S8O0 p w inside
  · subst k
    have same : P768L26754S10O0.box = b := Option.some.inj (sourceP768L26754S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0074.rowP768L26754S10O0 p w inside
  · subst k
    have same : P768L26754S11O0.box = b := Option.some.inj (sourceP768L26754S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0074.rowP768L26754S11O0 p w inside
  · subst k
    have same : P768L26754S13O0.box = b := Option.some.inj (sourceP768L26754S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0074.rowP768L26754S13O0 p w inside
  · subst k
    have same : P768L26754S14O0.box = b := Option.some.inj (sourceP768L26754S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0074.rowP768L26754S14O0 p w inside
  · subst k
    have same : P768L26767S2O0.box = b := Option.some.inj (sourceP768L26767S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0074.rowP768L26767S2O0 p w inside
  · subst k
    have same : P768L26767S3O0.box = b := Option.some.inj (sourceP768L26767S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0074.rowP768L26767S3O0 p w inside
  · subst k
    have same : P768L26805S2O0.box = b := Option.some.inj (sourceP768L26805S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0074.rowP768L26805S2O0 p w inside
  · subst k
    have same : P768L26811S0O0.box = b := Option.some.inj (sourceP768L26811S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0074.rowP768L26811S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0074
