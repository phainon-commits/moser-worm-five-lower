import Cloud.Route.Crop.AppliedLinksPart0768Block0070
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0070
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,26497,9,0),P768L26497S9O0.box),((768,26497,10,0),P768L26497S10O0.box),((768,26497,11,0),P768L26497S11O0.box),((768,26497,12,0),P768L26497S12O0.box),((768,26497,13,0),P768L26497S13O0.box),((768,26497,14,0),P768L26497S14O0.box),((768,26497,15,0),P768L26497S15O0.box),((768,26497,16,0),P768L26497S16O0.box),((768,26497,17,0),P768L26497S17O0.box),((768,26497,18,0),P768L26497S18O0.box),((768,26497,19,0),P768L26497S19O0.box),((768,26501,4,0),P768L26501S4O0.box),((768,26501,5,0),P768L26501S5O0.box),((768,26501,8,0),P768L26501S8O0.box),((768,26501,10,0),P768L26501S10O0.box),((768,26510,3,0),P768L26510S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L26497S9O0 : source (768,26497,9,0) = some P768L26497S9O0.box := by decide +kernel
theorem sourceP768L26497S10O0 : source (768,26497,10,0) = some P768L26497S10O0.box := by decide +kernel
theorem sourceP768L26497S11O0 : source (768,26497,11,0) = some P768L26497S11O0.box := by decide +kernel
theorem sourceP768L26497S12O0 : source (768,26497,12,0) = some P768L26497S12O0.box := by decide +kernel
theorem sourceP768L26497S13O0 : source (768,26497,13,0) = some P768L26497S13O0.box := by decide +kernel
theorem sourceP768L26497S14O0 : source (768,26497,14,0) = some P768L26497S14O0.box := by decide +kernel
theorem sourceP768L26497S15O0 : source (768,26497,15,0) = some P768L26497S15O0.box := by decide +kernel
theorem sourceP768L26497S16O0 : source (768,26497,16,0) = some P768L26497S16O0.box := by decide +kernel
theorem sourceP768L26497S17O0 : source (768,26497,17,0) = some P768L26497S17O0.box := by decide +kernel
theorem sourceP768L26497S18O0 : source (768,26497,18,0) = some P768L26497S18O0.box := by decide +kernel
theorem sourceP768L26497S19O0 : source (768,26497,19,0) = some P768L26497S19O0.box := by decide +kernel
theorem sourceP768L26501S4O0 : source (768,26501,4,0) = some P768L26501S4O0.box := by decide +kernel
theorem sourceP768L26501S5O0 : source (768,26501,5,0) = some P768L26501S5O0.box := by decide +kernel
theorem sourceP768L26501S8O0 : source (768,26501,8,0) = some P768L26501S8O0.box := by decide +kernel
theorem sourceP768L26501S10O0 : source (768,26501,10,0) = some P768L26501S10O0.box := by decide +kernel
theorem sourceP768L26510S3O0 : source (768,26510,3,0) = some P768L26510S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,26497,9,0) ∨ k = (768,26497,10,0) ∨ k = (768,26497,11,0) ∨ k = (768,26497,12,0) ∨ k = (768,26497,13,0) ∨ k = (768,26497,14,0) ∨ k = (768,26497,15,0) ∨ k = (768,26497,16,0) ∨ k = (768,26497,17,0) ∨ k = (768,26497,18,0) ∨ k = (768,26497,19,0) ∨ k = (768,26501,4,0) ∨ k = (768,26501,5,0) ∨ k = (768,26501,8,0) ∨ k = (768,26501,10,0) ∨ k = (768,26510,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L26497S9O0.box = b := Option.some.inj (sourceP768L26497S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0070.rowP768L26497S9O0 p w inside
  · subst k
    have same : P768L26497S10O0.box = b := Option.some.inj (sourceP768L26497S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0070.rowP768L26497S10O0 p w inside
  · subst k
    have same : P768L26497S11O0.box = b := Option.some.inj (sourceP768L26497S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0070.rowP768L26497S11O0 p w inside
  · subst k
    have same : P768L26497S12O0.box = b := Option.some.inj (sourceP768L26497S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0070.rowP768L26497S12O0 p w inside
  · subst k
    have same : P768L26497S13O0.box = b := Option.some.inj (sourceP768L26497S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0070.rowP768L26497S13O0 p w inside
  · subst k
    have same : P768L26497S14O0.box = b := Option.some.inj (sourceP768L26497S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0070.rowP768L26497S14O0 p w inside
  · subst k
    have same : P768L26497S15O0.box = b := Option.some.inj (sourceP768L26497S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0070.rowP768L26497S15O0 p w inside
  · subst k
    have same : P768L26497S16O0.box = b := Option.some.inj (sourceP768L26497S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0070.rowP768L26497S16O0 p w inside
  · subst k
    have same : P768L26497S17O0.box = b := Option.some.inj (sourceP768L26497S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0070.rowP768L26497S17O0 p w inside
  · subst k
    have same : P768L26497S18O0.box = b := Option.some.inj (sourceP768L26497S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0070.rowP768L26497S18O0 p w inside
  · subst k
    have same : P768L26497S19O0.box = b := Option.some.inj (sourceP768L26497S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0070.rowP768L26497S19O0 p w inside
  · subst k
    have same : P768L26501S4O0.box = b := Option.some.inj (sourceP768L26501S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0070.rowP768L26501S4O0 p w inside
  · subst k
    have same : P768L26501S5O0.box = b := Option.some.inj (sourceP768L26501S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0070.rowP768L26501S5O0 p w inside
  · subst k
    have same : P768L26501S8O0.box = b := Option.some.inj (sourceP768L26501S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0070.rowP768L26501S8O0 p w inside
  · subst k
    have same : P768L26501S10O0.box = b := Option.some.inj (sourceP768L26501S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0070.rowP768L26501S10O0 p w inside
  · subst k
    have same : P768L26510S3O0.box = b := Option.some.inj (sourceP768L26510S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0070.rowP768L26510S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0070
