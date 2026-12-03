import Cloud.Route.Crop.AppliedLinksPart0768Block0229
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0229
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,30468,2,0),P768L30468S2O0.box),((768,30468,3,0),P768L30468S3O0.box),((768,30470,5,0),P768L30470S5O0.box),((768,30470,6,0),P768L30470S6O0.box),((768,30470,7,0),P768L30470S7O0.box),((768,30470,8,0),P768L30470S8O0.box),((768,30471,2,0),P768L30471S2O0.box),((768,30471,3,0),P768L30471S3O0.box),((768,30471,10,0),P768L30471S10O0.box),((768,30471,11,0),P768L30471S11O0.box),((768,30471,12,0),P768L30471S12O0.box),((768,30471,13,0),P768L30471S13O0.box),((768,30475,1,0),P768L30475S1O0.box),((768,30475,3,0),P768L30475S3O0.box),((768,30475,12,0),P768L30475S12O0.box),((768,30480,5,0),P768L30480S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L30468S2O0 : source (768,30468,2,0) = some P768L30468S2O0.box := by decide +kernel
theorem sourceP768L30468S3O0 : source (768,30468,3,0) = some P768L30468S3O0.box := by decide +kernel
theorem sourceP768L30470S5O0 : source (768,30470,5,0) = some P768L30470S5O0.box := by decide +kernel
theorem sourceP768L30470S6O0 : source (768,30470,6,0) = some P768L30470S6O0.box := by decide +kernel
theorem sourceP768L30470S7O0 : source (768,30470,7,0) = some P768L30470S7O0.box := by decide +kernel
theorem sourceP768L30470S8O0 : source (768,30470,8,0) = some P768L30470S8O0.box := by decide +kernel
theorem sourceP768L30471S2O0 : source (768,30471,2,0) = some P768L30471S2O0.box := by decide +kernel
theorem sourceP768L30471S3O0 : source (768,30471,3,0) = some P768L30471S3O0.box := by decide +kernel
theorem sourceP768L30471S10O0 : source (768,30471,10,0) = some P768L30471S10O0.box := by decide +kernel
theorem sourceP768L30471S11O0 : source (768,30471,11,0) = some P768L30471S11O0.box := by decide +kernel
theorem sourceP768L30471S12O0 : source (768,30471,12,0) = some P768L30471S12O0.box := by decide +kernel
theorem sourceP768L30471S13O0 : source (768,30471,13,0) = some P768L30471S13O0.box := by decide +kernel
theorem sourceP768L30475S1O0 : source (768,30475,1,0) = some P768L30475S1O0.box := by decide +kernel
theorem sourceP768L30475S3O0 : source (768,30475,3,0) = some P768L30475S3O0.box := by decide +kernel
theorem sourceP768L30475S12O0 : source (768,30475,12,0) = some P768L30475S12O0.box := by decide +kernel
theorem sourceP768L30480S5O0 : source (768,30480,5,0) = some P768L30480S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,30468,2,0) ∨ k = (768,30468,3,0) ∨ k = (768,30470,5,0) ∨ k = (768,30470,6,0) ∨ k = (768,30470,7,0) ∨ k = (768,30470,8,0) ∨ k = (768,30471,2,0) ∨ k = (768,30471,3,0) ∨ k = (768,30471,10,0) ∨ k = (768,30471,11,0) ∨ k = (768,30471,12,0) ∨ k = (768,30471,13,0) ∨ k = (768,30475,1,0) ∨ k = (768,30475,3,0) ∨ k = (768,30475,12,0) ∨ k = (768,30480,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L30468S2O0.box = b := Option.some.inj (sourceP768L30468S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0229.rowP768L30468S2O0 p w inside
  · subst k
    have same : P768L30468S3O0.box = b := Option.some.inj (sourceP768L30468S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0229.rowP768L30468S3O0 p w inside
  · subst k
    have same : P768L30470S5O0.box = b := Option.some.inj (sourceP768L30470S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0229.rowP768L30470S5O0 p w inside
  · subst k
    have same : P768L30470S6O0.box = b := Option.some.inj (sourceP768L30470S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0229.rowP768L30470S6O0 p w inside
  · subst k
    have same : P768L30470S7O0.box = b := Option.some.inj (sourceP768L30470S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0229.rowP768L30470S7O0 p w inside
  · subst k
    have same : P768L30470S8O0.box = b := Option.some.inj (sourceP768L30470S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0229.rowP768L30470S8O0 p w inside
  · subst k
    have same : P768L30471S2O0.box = b := Option.some.inj (sourceP768L30471S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0229.rowP768L30471S2O0 p w inside
  · subst k
    have same : P768L30471S3O0.box = b := Option.some.inj (sourceP768L30471S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0229.rowP768L30471S3O0 p w inside
  · subst k
    have same : P768L30471S10O0.box = b := Option.some.inj (sourceP768L30471S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0229.rowP768L30471S10O0 p w inside
  · subst k
    have same : P768L30471S11O0.box = b := Option.some.inj (sourceP768L30471S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0229.rowP768L30471S11O0 p w inside
  · subst k
    have same : P768L30471S12O0.box = b := Option.some.inj (sourceP768L30471S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0229.rowP768L30471S12O0 p w inside
  · subst k
    have same : P768L30471S13O0.box = b := Option.some.inj (sourceP768L30471S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0229.rowP768L30471S13O0 p w inside
  · subst k
    have same : P768L30475S1O0.box = b := Option.some.inj (sourceP768L30475S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0229.rowP768L30475S1O0 p w inside
  · subst k
    have same : P768L30475S3O0.box = b := Option.some.inj (sourceP768L30475S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0229.rowP768L30475S3O0 p w inside
  · subst k
    have same : P768L30475S12O0.box = b := Option.some.inj (sourceP768L30475S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0229.rowP768L30475S12O0 p w inside
  · subst k
    have same : P768L30480S5O0.box = b := Option.some.inj (sourceP768L30480S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0229.rowP768L30480S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0229
