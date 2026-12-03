import Cloud.Route.Crop.AppliedLinksPart0768Block0211
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0211
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,30039,7,0),P768L30039S7O0.box),((768,30039,12,0),P768L30039S12O0.box),((768,30039,13,0),P768L30039S13O0.box),((768,30046,1,0),P768L30046S1O0.box),((768,30054,1,0),P768L30054S1O0.box),((768,30063,6,0),P768L30063S6O0.box),((768,30063,7,0),P768L30063S7O0.box),((768,30063,12,0),P768L30063S12O0.box),((768,30063,13,0),P768L30063S13O0.box),((768,30064,2,0),P768L30064S2O0.box),((768,30064,4,0),P768L30064S4O0.box),((768,30067,0,0),P768L30067S0O0.box),((768,30067,3,0),P768L30067S3O0.box),((768,30072,1,0),P768L30072S1O0.box),((768,30078,1,0),P768L30078S1O0.box),((768,30083,12,0),P768L30083S12O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L30039S7O0 : source (768,30039,7,0) = some P768L30039S7O0.box := by decide +kernel
theorem sourceP768L30039S12O0 : source (768,30039,12,0) = some P768L30039S12O0.box := by decide +kernel
theorem sourceP768L30039S13O0 : source (768,30039,13,0) = some P768L30039S13O0.box := by decide +kernel
theorem sourceP768L30046S1O0 : source (768,30046,1,0) = some P768L30046S1O0.box := by decide +kernel
theorem sourceP768L30054S1O0 : source (768,30054,1,0) = some P768L30054S1O0.box := by decide +kernel
theorem sourceP768L30063S6O0 : source (768,30063,6,0) = some P768L30063S6O0.box := by decide +kernel
theorem sourceP768L30063S7O0 : source (768,30063,7,0) = some P768L30063S7O0.box := by decide +kernel
theorem sourceP768L30063S12O0 : source (768,30063,12,0) = some P768L30063S12O0.box := by decide +kernel
theorem sourceP768L30063S13O0 : source (768,30063,13,0) = some P768L30063S13O0.box := by decide +kernel
theorem sourceP768L30064S2O0 : source (768,30064,2,0) = some P768L30064S2O0.box := by decide +kernel
theorem sourceP768L30064S4O0 : source (768,30064,4,0) = some P768L30064S4O0.box := by decide +kernel
theorem sourceP768L30067S0O0 : source (768,30067,0,0) = some P768L30067S0O0.box := by decide +kernel
theorem sourceP768L30067S3O0 : source (768,30067,3,0) = some P768L30067S3O0.box := by decide +kernel
theorem sourceP768L30072S1O0 : source (768,30072,1,0) = some P768L30072S1O0.box := by decide +kernel
theorem sourceP768L30078S1O0 : source (768,30078,1,0) = some P768L30078S1O0.box := by decide +kernel
theorem sourceP768L30083S12O0 : source (768,30083,12,0) = some P768L30083S12O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,30039,7,0) ∨ k = (768,30039,12,0) ∨ k = (768,30039,13,0) ∨ k = (768,30046,1,0) ∨ k = (768,30054,1,0) ∨ k = (768,30063,6,0) ∨ k = (768,30063,7,0) ∨ k = (768,30063,12,0) ∨ k = (768,30063,13,0) ∨ k = (768,30064,2,0) ∨ k = (768,30064,4,0) ∨ k = (768,30067,0,0) ∨ k = (768,30067,3,0) ∨ k = (768,30072,1,0) ∨ k = (768,30078,1,0) ∨ k = (768,30083,12,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L30039S7O0.box = b := Option.some.inj (sourceP768L30039S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0211.rowP768L30039S7O0 p w inside
  · subst k
    have same : P768L30039S12O0.box = b := Option.some.inj (sourceP768L30039S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0211.rowP768L30039S12O0 p w inside
  · subst k
    have same : P768L30039S13O0.box = b := Option.some.inj (sourceP768L30039S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0211.rowP768L30039S13O0 p w inside
  · subst k
    have same : P768L30046S1O0.box = b := Option.some.inj (sourceP768L30046S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0211.rowP768L30046S1O0 p w inside
  · subst k
    have same : P768L30054S1O0.box = b := Option.some.inj (sourceP768L30054S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0211.rowP768L30054S1O0 p w inside
  · subst k
    have same : P768L30063S6O0.box = b := Option.some.inj (sourceP768L30063S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0211.rowP768L30063S6O0 p w inside
  · subst k
    have same : P768L30063S7O0.box = b := Option.some.inj (sourceP768L30063S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0211.rowP768L30063S7O0 p w inside
  · subst k
    have same : P768L30063S12O0.box = b := Option.some.inj (sourceP768L30063S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0211.rowP768L30063S12O0 p w inside
  · subst k
    have same : P768L30063S13O0.box = b := Option.some.inj (sourceP768L30063S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0211.rowP768L30063S13O0 p w inside
  · subst k
    have same : P768L30064S2O0.box = b := Option.some.inj (sourceP768L30064S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0211.rowP768L30064S2O0 p w inside
  · subst k
    have same : P768L30064S4O0.box = b := Option.some.inj (sourceP768L30064S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0211.rowP768L30064S4O0 p w inside
  · subst k
    have same : P768L30067S0O0.box = b := Option.some.inj (sourceP768L30067S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0211.rowP768L30067S0O0 p w inside
  · subst k
    have same : P768L30067S3O0.box = b := Option.some.inj (sourceP768L30067S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0211.rowP768L30067S3O0 p w inside
  · subst k
    have same : P768L30072S1O0.box = b := Option.some.inj (sourceP768L30072S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0211.rowP768L30072S1O0 p w inside
  · subst k
    have same : P768L30078S1O0.box = b := Option.some.inj (sourceP768L30078S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0211.rowP768L30078S1O0 p w inside
  · subst k
    have same : P768L30083S12O0.box = b := Option.some.inj (sourceP768L30083S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0211.rowP768L30083S12O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0211
