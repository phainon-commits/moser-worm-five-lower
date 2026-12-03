import Cloud.Route.Crop.AppliedLinksPart0369Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,506,1,0),P369L506S1O0.box),((369,506,2,0),P369L506S2O0.box),((369,506,3,0),P369L506S3O0.box),((369,506,4,0),P369L506S4O0.box),((369,506,5,0),P369L506S5O0.box),((369,506,11,0),P369L506S11O0.box),((369,506,12,0),P369L506S12O0.box),((369,506,13,0),P369L506S13O0.box),((369,507,3,0),P369L507S3O0.box),((369,507,4,0),P369L507S4O0.box),((369,507,7,0),P369L507S7O0.box),((369,507,8,0),P369L507S8O0.box),((369,507,9,0),P369L507S9O0.box),((369,526,0,0),P369L526S0O0.box),((369,526,1,0),P369L526S1O0.box),((369,526,2,0),P369L526S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L506S1O0 : source (369,506,1,0) = some P369L506S1O0.box := by decide +kernel
theorem sourceP369L506S2O0 : source (369,506,2,0) = some P369L506S2O0.box := by decide +kernel
theorem sourceP369L506S3O0 : source (369,506,3,0) = some P369L506S3O0.box := by decide +kernel
theorem sourceP369L506S4O0 : source (369,506,4,0) = some P369L506S4O0.box := by decide +kernel
theorem sourceP369L506S5O0 : source (369,506,5,0) = some P369L506S5O0.box := by decide +kernel
theorem sourceP369L506S11O0 : source (369,506,11,0) = some P369L506S11O0.box := by decide +kernel
theorem sourceP369L506S12O0 : source (369,506,12,0) = some P369L506S12O0.box := by decide +kernel
theorem sourceP369L506S13O0 : source (369,506,13,0) = some P369L506S13O0.box := by decide +kernel
theorem sourceP369L507S3O0 : source (369,507,3,0) = some P369L507S3O0.box := by decide +kernel
theorem sourceP369L507S4O0 : source (369,507,4,0) = some P369L507S4O0.box := by decide +kernel
theorem sourceP369L507S7O0 : source (369,507,7,0) = some P369L507S7O0.box := by decide +kernel
theorem sourceP369L507S8O0 : source (369,507,8,0) = some P369L507S8O0.box := by decide +kernel
theorem sourceP369L507S9O0 : source (369,507,9,0) = some P369L507S9O0.box := by decide +kernel
theorem sourceP369L526S0O0 : source (369,526,0,0) = some P369L526S0O0.box := by decide +kernel
theorem sourceP369L526S1O0 : source (369,526,1,0) = some P369L526S1O0.box := by decide +kernel
theorem sourceP369L526S2O0 : source (369,526,2,0) = some P369L526S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,506,1,0) ∨ k = (369,506,2,0) ∨ k = (369,506,3,0) ∨ k = (369,506,4,0) ∨ k = (369,506,5,0) ∨ k = (369,506,11,0) ∨ k = (369,506,12,0) ∨ k = (369,506,13,0) ∨ k = (369,507,3,0) ∨ k = (369,507,4,0) ∨ k = (369,507,7,0) ∨ k = (369,507,8,0) ∨ k = (369,507,9,0) ∨ k = (369,526,0,0) ∨ k = (369,526,1,0) ∨ k = (369,526,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L506S1O0.box = b := Option.some.inj (sourceP369L506S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0002.rowP369L506S1O0 p w inside
  · subst k
    have same : P369L506S2O0.box = b := Option.some.inj (sourceP369L506S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0002.rowP369L506S2O0 p w inside
  · subst k
    have same : P369L506S3O0.box = b := Option.some.inj (sourceP369L506S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0002.rowP369L506S3O0 p w inside
  · subst k
    have same : P369L506S4O0.box = b := Option.some.inj (sourceP369L506S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0002.rowP369L506S4O0 p w inside
  · subst k
    have same : P369L506S5O0.box = b := Option.some.inj (sourceP369L506S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0002.rowP369L506S5O0 p w inside
  · subst k
    have same : P369L506S11O0.box = b := Option.some.inj (sourceP369L506S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0002.rowP369L506S11O0 p w inside
  · subst k
    have same : P369L506S12O0.box = b := Option.some.inj (sourceP369L506S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0002.rowP369L506S12O0 p w inside
  · subst k
    have same : P369L506S13O0.box = b := Option.some.inj (sourceP369L506S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0002.rowP369L506S13O0 p w inside
  · subst k
    have same : P369L507S3O0.box = b := Option.some.inj (sourceP369L507S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0002.rowP369L507S3O0 p w inside
  · subst k
    have same : P369L507S4O0.box = b := Option.some.inj (sourceP369L507S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0002.rowP369L507S4O0 p w inside
  · subst k
    have same : P369L507S7O0.box = b := Option.some.inj (sourceP369L507S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0002.rowP369L507S7O0 p w inside
  · subst k
    have same : P369L507S8O0.box = b := Option.some.inj (sourceP369L507S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0002.rowP369L507S8O0 p w inside
  · subst k
    have same : P369L507S9O0.box = b := Option.some.inj (sourceP369L507S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0002.rowP369L507S9O0 p w inside
  · subst k
    have same : P369L526S0O0.box = b := Option.some.inj (sourceP369L526S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0002.rowP369L526S0O0 p w inside
  · subst k
    have same : P369L526S1O0.box = b := Option.some.inj (sourceP369L526S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0002.rowP369L526S1O0 p w inside
  · subst k
    have same : P369L526S2O0.box = b := Option.some.inj (sourceP369L526S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0002.rowP369L526S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0002
