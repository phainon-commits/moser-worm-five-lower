import Cloud.Route.Crop.AppliedLinksPart0768Block0110
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0110
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27505,3,0),P768L27505S3O0.box),((768,27505,4,0),P768L27505S4O0.box),((768,27505,6,0),P768L27505S6O0.box),((768,27505,7,0),P768L27505S7O0.box),((768,27505,8,0),P768L27505S8O0.box),((768,27507,0,0),P768L27507S0O0.box),((768,27507,1,0),P768L27507S1O0.box),((768,27507,3,0),P768L27507S3O0.box),((768,27507,4,0),P768L27507S4O0.box),((768,27508,1,0),P768L27508S1O0.box),((768,27508,2,0),P768L27508S2O0.box),((768,27508,3,0),P768L27508S3O0.box),((768,27508,6,0),P768L27508S6O0.box),((768,27509,1,0),P768L27509S1O0.box),((768,27509,2,0),P768L27509S2O0.box),((768,27509,3,0),P768L27509S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27505S3O0 : source (768,27505,3,0) = some P768L27505S3O0.box := by decide +kernel
theorem sourceP768L27505S4O0 : source (768,27505,4,0) = some P768L27505S4O0.box := by decide +kernel
theorem sourceP768L27505S6O0 : source (768,27505,6,0) = some P768L27505S6O0.box := by decide +kernel
theorem sourceP768L27505S7O0 : source (768,27505,7,0) = some P768L27505S7O0.box := by decide +kernel
theorem sourceP768L27505S8O0 : source (768,27505,8,0) = some P768L27505S8O0.box := by decide +kernel
theorem sourceP768L27507S0O0 : source (768,27507,0,0) = some P768L27507S0O0.box := by decide +kernel
theorem sourceP768L27507S1O0 : source (768,27507,1,0) = some P768L27507S1O0.box := by decide +kernel
theorem sourceP768L27507S3O0 : source (768,27507,3,0) = some P768L27507S3O0.box := by decide +kernel
theorem sourceP768L27507S4O0 : source (768,27507,4,0) = some P768L27507S4O0.box := by decide +kernel
theorem sourceP768L27508S1O0 : source (768,27508,1,0) = some P768L27508S1O0.box := by decide +kernel
theorem sourceP768L27508S2O0 : source (768,27508,2,0) = some P768L27508S2O0.box := by decide +kernel
theorem sourceP768L27508S3O0 : source (768,27508,3,0) = some P768L27508S3O0.box := by decide +kernel
theorem sourceP768L27508S6O0 : source (768,27508,6,0) = some P768L27508S6O0.box := by decide +kernel
theorem sourceP768L27509S1O0 : source (768,27509,1,0) = some P768L27509S1O0.box := by decide +kernel
theorem sourceP768L27509S2O0 : source (768,27509,2,0) = some P768L27509S2O0.box := by decide +kernel
theorem sourceP768L27509S3O0 : source (768,27509,3,0) = some P768L27509S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27505,3,0) ∨ k = (768,27505,4,0) ∨ k = (768,27505,6,0) ∨ k = (768,27505,7,0) ∨ k = (768,27505,8,0) ∨ k = (768,27507,0,0) ∨ k = (768,27507,1,0) ∨ k = (768,27507,3,0) ∨ k = (768,27507,4,0) ∨ k = (768,27508,1,0) ∨ k = (768,27508,2,0) ∨ k = (768,27508,3,0) ∨ k = (768,27508,6,0) ∨ k = (768,27509,1,0) ∨ k = (768,27509,2,0) ∨ k = (768,27509,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27505S3O0.box = b := Option.some.inj (sourceP768L27505S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0110.rowP768L27505S3O0 p w inside
  · subst k
    have same : P768L27505S4O0.box = b := Option.some.inj (sourceP768L27505S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0110.rowP768L27505S4O0 p w inside
  · subst k
    have same : P768L27505S6O0.box = b := Option.some.inj (sourceP768L27505S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0110.rowP768L27505S6O0 p w inside
  · subst k
    have same : P768L27505S7O0.box = b := Option.some.inj (sourceP768L27505S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0110.rowP768L27505S7O0 p w inside
  · subst k
    have same : P768L27505S8O0.box = b := Option.some.inj (sourceP768L27505S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0110.rowP768L27505S8O0 p w inside
  · subst k
    have same : P768L27507S0O0.box = b := Option.some.inj (sourceP768L27507S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0110.rowP768L27507S0O0 p w inside
  · subst k
    have same : P768L27507S1O0.box = b := Option.some.inj (sourceP768L27507S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0110.rowP768L27507S1O0 p w inside
  · subst k
    have same : P768L27507S3O0.box = b := Option.some.inj (sourceP768L27507S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0110.rowP768L27507S3O0 p w inside
  · subst k
    have same : P768L27507S4O0.box = b := Option.some.inj (sourceP768L27507S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0110.rowP768L27507S4O0 p w inside
  · subst k
    have same : P768L27508S1O0.box = b := Option.some.inj (sourceP768L27508S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0110.rowP768L27508S1O0 p w inside
  · subst k
    have same : P768L27508S2O0.box = b := Option.some.inj (sourceP768L27508S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0110.rowP768L27508S2O0 p w inside
  · subst k
    have same : P768L27508S3O0.box = b := Option.some.inj (sourceP768L27508S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0110.rowP768L27508S3O0 p w inside
  · subst k
    have same : P768L27508S6O0.box = b := Option.some.inj (sourceP768L27508S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0110.rowP768L27508S6O0 p w inside
  · subst k
    have same : P768L27509S1O0.box = b := Option.some.inj (sourceP768L27509S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0110.rowP768L27509S1O0 p w inside
  · subst k
    have same : P768L27509S2O0.box = b := Option.some.inj (sourceP768L27509S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0110.rowP768L27509S2O0 p w inside
  · subst k
    have same : P768L27509S3O0.box = b := Option.some.inj (sourceP768L27509S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0110.rowP768L27509S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0110
