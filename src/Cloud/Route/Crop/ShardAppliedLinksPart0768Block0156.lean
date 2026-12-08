import Cloud.Route.Crop.AppliedLinksPart0768Block0156
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0156
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27707,19,0),P768L27707S19O0.box),((768,27707,20,0),P768L27707S20O0.box),((768,27708,1,0),P768L27708S1O0.box),((768,27708,2,0),P768L27708S2O0.box),((768,27708,3,0),P768L27708S3O0.box),((768,27708,4,0),P768L27708S4O0.box),((768,27708,5,0),P768L27708S5O0.box),((768,27708,6,0),P768L27708S6O0.box),((768,27708,7,0),P768L27708S7O0.box),((768,27709,1,0),P768L27709S1O0.box),((768,27709,2,0),P768L27709S2O0.box),((768,27709,3,0),P768L27709S3O0.box),((768,27709,4,0),P768L27709S4O0.box),((768,27709,7,0),P768L27709S7O0.box),((768,27709,8,0),P768L27709S8O0.box),((768,27709,10,0),P768L27709S10O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27707S19O0 : source (768,27707,19,0) = some P768L27707S19O0.box := by decide +kernel
theorem sourceP768L27707S20O0 : source (768,27707,20,0) = some P768L27707S20O0.box := by decide +kernel
theorem sourceP768L27708S1O0 : source (768,27708,1,0) = some P768L27708S1O0.box := by decide +kernel
theorem sourceP768L27708S2O0 : source (768,27708,2,0) = some P768L27708S2O0.box := by decide +kernel
theorem sourceP768L27708S3O0 : source (768,27708,3,0) = some P768L27708S3O0.box := by decide +kernel
theorem sourceP768L27708S4O0 : source (768,27708,4,0) = some P768L27708S4O0.box := by decide +kernel
theorem sourceP768L27708S5O0 : source (768,27708,5,0) = some P768L27708S5O0.box := by decide +kernel
theorem sourceP768L27708S6O0 : source (768,27708,6,0) = some P768L27708S6O0.box := by decide +kernel
theorem sourceP768L27708S7O0 : source (768,27708,7,0) = some P768L27708S7O0.box := by decide +kernel
theorem sourceP768L27709S1O0 : source (768,27709,1,0) = some P768L27709S1O0.box := by decide +kernel
theorem sourceP768L27709S2O0 : source (768,27709,2,0) = some P768L27709S2O0.box := by decide +kernel
theorem sourceP768L27709S3O0 : source (768,27709,3,0) = some P768L27709S3O0.box := by decide +kernel
theorem sourceP768L27709S4O0 : source (768,27709,4,0) = some P768L27709S4O0.box := by decide +kernel
theorem sourceP768L27709S7O0 : source (768,27709,7,0) = some P768L27709S7O0.box := by decide +kernel
theorem sourceP768L27709S8O0 : source (768,27709,8,0) = some P768L27709S8O0.box := by decide +kernel
theorem sourceP768L27709S10O0 : source (768,27709,10,0) = some P768L27709S10O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27707,19,0) ∨ k = (768,27707,20,0) ∨ k = (768,27708,1,0) ∨ k = (768,27708,2,0) ∨ k = (768,27708,3,0) ∨ k = (768,27708,4,0) ∨ k = (768,27708,5,0) ∨ k = (768,27708,6,0) ∨ k = (768,27708,7,0) ∨ k = (768,27709,1,0) ∨ k = (768,27709,2,0) ∨ k = (768,27709,3,0) ∨ k = (768,27709,4,0) ∨ k = (768,27709,7,0) ∨ k = (768,27709,8,0) ∨ k = (768,27709,10,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27707S19O0.box = b := Option.some.inj (sourceP768L27707S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0156.rowP768L27707S19O0 p w inside
  · subst k
    have same : P768L27707S20O0.box = b := Option.some.inj (sourceP768L27707S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0156.rowP768L27707S20O0 p w inside
  · subst k
    have same : P768L27708S1O0.box = b := Option.some.inj (sourceP768L27708S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0156.rowP768L27708S1O0 p w inside
  · subst k
    have same : P768L27708S2O0.box = b := Option.some.inj (sourceP768L27708S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0156.rowP768L27708S2O0 p w inside
  · subst k
    have same : P768L27708S3O0.box = b := Option.some.inj (sourceP768L27708S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0156.rowP768L27708S3O0 p w inside
  · subst k
    have same : P768L27708S4O0.box = b := Option.some.inj (sourceP768L27708S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0156.rowP768L27708S4O0 p w inside
  · subst k
    have same : P768L27708S5O0.box = b := Option.some.inj (sourceP768L27708S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0156.rowP768L27708S5O0 p w inside
  · subst k
    have same : P768L27708S6O0.box = b := Option.some.inj (sourceP768L27708S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0156.rowP768L27708S6O0 p w inside
  · subst k
    have same : P768L27708S7O0.box = b := Option.some.inj (sourceP768L27708S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0156.rowP768L27708S7O0 p w inside
  · subst k
    have same : P768L27709S1O0.box = b := Option.some.inj (sourceP768L27709S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0156.rowP768L27709S1O0 p w inside
  · subst k
    have same : P768L27709S2O0.box = b := Option.some.inj (sourceP768L27709S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0156.rowP768L27709S2O0 p w inside
  · subst k
    have same : P768L27709S3O0.box = b := Option.some.inj (sourceP768L27709S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0156.rowP768L27709S3O0 p w inside
  · subst k
    have same : P768L27709S4O0.box = b := Option.some.inj (sourceP768L27709S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0156.rowP768L27709S4O0 p w inside
  · subst k
    have same : P768L27709S7O0.box = b := Option.some.inj (sourceP768L27709S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0156.rowP768L27709S7O0 p w inside
  · subst k
    have same : P768L27709S8O0.box = b := Option.some.inj (sourceP768L27709S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0156.rowP768L27709S8O0 p w inside
  · subst k
    have same : P768L27709S10O0.box = b := Option.some.inj (sourceP768L27709S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0156.rowP768L27709S10O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0156
