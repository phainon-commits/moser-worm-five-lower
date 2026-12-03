import Cloud.Route.Crop.AppliedLinksPart0369Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,318,2,0),P369L318S2O0.box),((369,318,3,0),P369L318S3O0.box),((369,467,0,0),P369L467S0O0.box),((369,471,1,0),P369L471S1O0.box),((369,471,3,0),P369L471S3O0.box),((369,471,4,0),P369L471S4O0.box),((369,486,0,0),P369L486S0O0.box),((369,492,1,0),P369L492S1O0.box),((369,493,6,0),P369L493S6O0.box),((369,493,7,0),P369L493S7O0.box),((369,494,3,0),P369L494S3O0.box),((369,494,12,0),P369L494S12O0.box),((369,497,3,0),P369L497S3O0.box),((369,497,6,0),P369L497S6O0.box),((369,498,3,0),P369L498S3O0.box),((369,498,9,0),P369L498S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L318S2O0 : source (369,318,2,0) = some P369L318S2O0.box := by decide +kernel
theorem sourceP369L318S3O0 : source (369,318,3,0) = some P369L318S3O0.box := by decide +kernel
theorem sourceP369L467S0O0 : source (369,467,0,0) = some P369L467S0O0.box := by decide +kernel
theorem sourceP369L471S1O0 : source (369,471,1,0) = some P369L471S1O0.box := by decide +kernel
theorem sourceP369L471S3O0 : source (369,471,3,0) = some P369L471S3O0.box := by decide +kernel
theorem sourceP369L471S4O0 : source (369,471,4,0) = some P369L471S4O0.box := by decide +kernel
theorem sourceP369L486S0O0 : source (369,486,0,0) = some P369L486S0O0.box := by decide +kernel
theorem sourceP369L492S1O0 : source (369,492,1,0) = some P369L492S1O0.box := by decide +kernel
theorem sourceP369L493S6O0 : source (369,493,6,0) = some P369L493S6O0.box := by decide +kernel
theorem sourceP369L493S7O0 : source (369,493,7,0) = some P369L493S7O0.box := by decide +kernel
theorem sourceP369L494S3O0 : source (369,494,3,0) = some P369L494S3O0.box := by decide +kernel
theorem sourceP369L494S12O0 : source (369,494,12,0) = some P369L494S12O0.box := by decide +kernel
theorem sourceP369L497S3O0 : source (369,497,3,0) = some P369L497S3O0.box := by decide +kernel
theorem sourceP369L497S6O0 : source (369,497,6,0) = some P369L497S6O0.box := by decide +kernel
theorem sourceP369L498S3O0 : source (369,498,3,0) = some P369L498S3O0.box := by decide +kernel
theorem sourceP369L498S9O0 : source (369,498,9,0) = some P369L498S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,318,2,0) ∨ k = (369,318,3,0) ∨ k = (369,467,0,0) ∨ k = (369,471,1,0) ∨ k = (369,471,3,0) ∨ k = (369,471,4,0) ∨ k = (369,486,0,0) ∨ k = (369,492,1,0) ∨ k = (369,493,6,0) ∨ k = (369,493,7,0) ∨ k = (369,494,3,0) ∨ k = (369,494,12,0) ∨ k = (369,497,3,0) ∨ k = (369,497,6,0) ∨ k = (369,498,3,0) ∨ k = (369,498,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L318S2O0.box = b := Option.some.inj (sourceP369L318S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0001.rowP369L318S2O0 p w inside
  · subst k
    have same : P369L318S3O0.box = b := Option.some.inj (sourceP369L318S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0001.rowP369L318S3O0 p w inside
  · subst k
    have same : P369L467S0O0.box = b := Option.some.inj (sourceP369L467S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0001.rowP369L467S0O0 p w inside
  · subst k
    have same : P369L471S1O0.box = b := Option.some.inj (sourceP369L471S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0001.rowP369L471S1O0 p w inside
  · subst k
    have same : P369L471S3O0.box = b := Option.some.inj (sourceP369L471S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0001.rowP369L471S3O0 p w inside
  · subst k
    have same : P369L471S4O0.box = b := Option.some.inj (sourceP369L471S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0001.rowP369L471S4O0 p w inside
  · subst k
    have same : P369L486S0O0.box = b := Option.some.inj (sourceP369L486S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0001.rowP369L486S0O0 p w inside
  · subst k
    have same : P369L492S1O0.box = b := Option.some.inj (sourceP369L492S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0001.rowP369L492S1O0 p w inside
  · subst k
    have same : P369L493S6O0.box = b := Option.some.inj (sourceP369L493S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0001.rowP369L493S6O0 p w inside
  · subst k
    have same : P369L493S7O0.box = b := Option.some.inj (sourceP369L493S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0001.rowP369L493S7O0 p w inside
  · subst k
    have same : P369L494S3O0.box = b := Option.some.inj (sourceP369L494S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0001.rowP369L494S3O0 p w inside
  · subst k
    have same : P369L494S12O0.box = b := Option.some.inj (sourceP369L494S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0001.rowP369L494S12O0 p w inside
  · subst k
    have same : P369L497S3O0.box = b := Option.some.inj (sourceP369L497S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0001.rowP369L497S3O0 p w inside
  · subst k
    have same : P369L497S6O0.box = b := Option.some.inj (sourceP369L497S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0001.rowP369L497S6O0 p w inside
  · subst k
    have same : P369L498S3O0.box = b := Option.some.inj (sourceP369L498S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0001.rowP369L498S3O0 p w inside
  · subst k
    have same : P369L498S9O0.box = b := Option.some.inj (sourceP369L498S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0001.rowP369L498S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0001
