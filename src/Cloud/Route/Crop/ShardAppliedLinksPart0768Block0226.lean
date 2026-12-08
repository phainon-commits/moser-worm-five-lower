import Cloud.Route.Crop.AppliedLinksPart0768Block0226
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0226
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,30384,3,0),P768L30384S3O0.box),((768,30384,6,0),P768L30384S6O0.box),((768,30384,7,0),P768L30384S7O0.box),((768,30384,16,0),P768L30384S16O0.box),((768,30384,18,0),P768L30384S18O0.box),((768,30389,13,0),P768L30389S13O0.box),((768,30389,28,0),P768L30389S28O0.box),((768,30389,31,0),P768L30389S31O0.box),((768,30389,33,0),P768L30389S33O0.box),((768,30392,7,0),P768L30392S7O0.box),((768,30392,10,0),P768L30392S10O0.box),((768,30393,0,0),P768L30393S0O0.box),((768,30393,1,0),P768L30393S1O0.box),((768,30393,2,0),P768L30393S2O0.box),((768,30393,3,0),P768L30393S3O0.box),((768,30393,4,0),P768L30393S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L30384S3O0 : source (768,30384,3,0) = some P768L30384S3O0.box := by decide +kernel
theorem sourceP768L30384S6O0 : source (768,30384,6,0) = some P768L30384S6O0.box := by decide +kernel
theorem sourceP768L30384S7O0 : source (768,30384,7,0) = some P768L30384S7O0.box := by decide +kernel
theorem sourceP768L30384S16O0 : source (768,30384,16,0) = some P768L30384S16O0.box := by decide +kernel
theorem sourceP768L30384S18O0 : source (768,30384,18,0) = some P768L30384S18O0.box := by decide +kernel
theorem sourceP768L30389S13O0 : source (768,30389,13,0) = some P768L30389S13O0.box := by decide +kernel
theorem sourceP768L30389S28O0 : source (768,30389,28,0) = some P768L30389S28O0.box := by decide +kernel
theorem sourceP768L30389S31O0 : source (768,30389,31,0) = some P768L30389S31O0.box := by decide +kernel
theorem sourceP768L30389S33O0 : source (768,30389,33,0) = some P768L30389S33O0.box := by decide +kernel
theorem sourceP768L30392S7O0 : source (768,30392,7,0) = some P768L30392S7O0.box := by decide +kernel
theorem sourceP768L30392S10O0 : source (768,30392,10,0) = some P768L30392S10O0.box := by decide +kernel
theorem sourceP768L30393S0O0 : source (768,30393,0,0) = some P768L30393S0O0.box := by decide +kernel
theorem sourceP768L30393S1O0 : source (768,30393,1,0) = some P768L30393S1O0.box := by decide +kernel
theorem sourceP768L30393S2O0 : source (768,30393,2,0) = some P768L30393S2O0.box := by decide +kernel
theorem sourceP768L30393S3O0 : source (768,30393,3,0) = some P768L30393S3O0.box := by decide +kernel
theorem sourceP768L30393S4O0 : source (768,30393,4,0) = some P768L30393S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,30384,3,0) ∨ k = (768,30384,6,0) ∨ k = (768,30384,7,0) ∨ k = (768,30384,16,0) ∨ k = (768,30384,18,0) ∨ k = (768,30389,13,0) ∨ k = (768,30389,28,0) ∨ k = (768,30389,31,0) ∨ k = (768,30389,33,0) ∨ k = (768,30392,7,0) ∨ k = (768,30392,10,0) ∨ k = (768,30393,0,0) ∨ k = (768,30393,1,0) ∨ k = (768,30393,2,0) ∨ k = (768,30393,3,0) ∨ k = (768,30393,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L30384S3O0.box = b := Option.some.inj (sourceP768L30384S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0226.rowP768L30384S3O0 p w inside
  · subst k
    have same : P768L30384S6O0.box = b := Option.some.inj (sourceP768L30384S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0226.rowP768L30384S6O0 p w inside
  · subst k
    have same : P768L30384S7O0.box = b := Option.some.inj (sourceP768L30384S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0226.rowP768L30384S7O0 p w inside
  · subst k
    have same : P768L30384S16O0.box = b := Option.some.inj (sourceP768L30384S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0226.rowP768L30384S16O0 p w inside
  · subst k
    have same : P768L30384S18O0.box = b := Option.some.inj (sourceP768L30384S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0226.rowP768L30384S18O0 p w inside
  · subst k
    have same : P768L30389S13O0.box = b := Option.some.inj (sourceP768L30389S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0226.rowP768L30389S13O0 p w inside
  · subst k
    have same : P768L30389S28O0.box = b := Option.some.inj (sourceP768L30389S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0226.rowP768L30389S28O0 p w inside
  · subst k
    have same : P768L30389S31O0.box = b := Option.some.inj (sourceP768L30389S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0226.rowP768L30389S31O0 p w inside
  · subst k
    have same : P768L30389S33O0.box = b := Option.some.inj (sourceP768L30389S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0226.rowP768L30389S33O0 p w inside
  · subst k
    have same : P768L30392S7O0.box = b := Option.some.inj (sourceP768L30392S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0226.rowP768L30392S7O0 p w inside
  · subst k
    have same : P768L30392S10O0.box = b := Option.some.inj (sourceP768L30392S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0226.rowP768L30392S10O0 p w inside
  · subst k
    have same : P768L30393S0O0.box = b := Option.some.inj (sourceP768L30393S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0226.rowP768L30393S0O0 p w inside
  · subst k
    have same : P768L30393S1O0.box = b := Option.some.inj (sourceP768L30393S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0226.rowP768L30393S1O0 p w inside
  · subst k
    have same : P768L30393S2O0.box = b := Option.some.inj (sourceP768L30393S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0226.rowP768L30393S2O0 p w inside
  · subst k
    have same : P768L30393S3O0.box = b := Option.some.inj (sourceP768L30393S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0226.rowP768L30393S3O0 p w inside
  · subst k
    have same : P768L30393S4O0.box = b := Option.some.inj (sourceP768L30393S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0226.rowP768L30393S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0226
