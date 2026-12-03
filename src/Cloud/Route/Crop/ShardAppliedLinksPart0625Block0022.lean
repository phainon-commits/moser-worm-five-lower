import Cloud.Route.Crop.AppliedLinksPart0625Block0022
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0022
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,3908,12,0),P625L3908S12O0.box),((625,3908,13,0),P625L3908S13O0.box),((625,3908,14,0),P625L3908S14O0.box),((625,3908,15,0),P625L3908S15O0.box),((625,3908,16,0),P625L3908S16O0.box),((625,3908,17,0),P625L3908S17O0.box),((625,3908,18,0),P625L3908S18O0.box),((625,3908,19,0),P625L3908S19O0.box),((625,3910,0,0),P625L3910S0O0.box),((625,3910,2,0),P625L3910S2O0.box),((625,3910,4,0),P625L3910S4O0.box),((625,3910,10,0),P625L3910S10O0.box),((625,3910,11,0),P625L3910S11O0.box),((625,3910,12,0),P625L3910S12O0.box),((625,3958,3,0),P625L3958S3O0.box),((625,3958,4,0),P625L3958S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L3908S12O0 : source (625,3908,12,0) = some P625L3908S12O0.box := by decide +kernel
theorem sourceP625L3908S13O0 : source (625,3908,13,0) = some P625L3908S13O0.box := by decide +kernel
theorem sourceP625L3908S14O0 : source (625,3908,14,0) = some P625L3908S14O0.box := by decide +kernel
theorem sourceP625L3908S15O0 : source (625,3908,15,0) = some P625L3908S15O0.box := by decide +kernel
theorem sourceP625L3908S16O0 : source (625,3908,16,0) = some P625L3908S16O0.box := by decide +kernel
theorem sourceP625L3908S17O0 : source (625,3908,17,0) = some P625L3908S17O0.box := by decide +kernel
theorem sourceP625L3908S18O0 : source (625,3908,18,0) = some P625L3908S18O0.box := by decide +kernel
theorem sourceP625L3908S19O0 : source (625,3908,19,0) = some P625L3908S19O0.box := by decide +kernel
theorem sourceP625L3910S0O0 : source (625,3910,0,0) = some P625L3910S0O0.box := by decide +kernel
theorem sourceP625L3910S2O0 : source (625,3910,2,0) = some P625L3910S2O0.box := by decide +kernel
theorem sourceP625L3910S4O0 : source (625,3910,4,0) = some P625L3910S4O0.box := by decide +kernel
theorem sourceP625L3910S10O0 : source (625,3910,10,0) = some P625L3910S10O0.box := by decide +kernel
theorem sourceP625L3910S11O0 : source (625,3910,11,0) = some P625L3910S11O0.box := by decide +kernel
theorem sourceP625L3910S12O0 : source (625,3910,12,0) = some P625L3910S12O0.box := by decide +kernel
theorem sourceP625L3958S3O0 : source (625,3958,3,0) = some P625L3958S3O0.box := by decide +kernel
theorem sourceP625L3958S4O0 : source (625,3958,4,0) = some P625L3958S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,3908,12,0) ∨ k = (625,3908,13,0) ∨ k = (625,3908,14,0) ∨ k = (625,3908,15,0) ∨ k = (625,3908,16,0) ∨ k = (625,3908,17,0) ∨ k = (625,3908,18,0) ∨ k = (625,3908,19,0) ∨ k = (625,3910,0,0) ∨ k = (625,3910,2,0) ∨ k = (625,3910,4,0) ∨ k = (625,3910,10,0) ∨ k = (625,3910,11,0) ∨ k = (625,3910,12,0) ∨ k = (625,3958,3,0) ∨ k = (625,3958,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L3908S12O0.box = b := Option.some.inj (sourceP625L3908S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0022.rowP625L3908S12O0 p w inside
  · subst k
    have same : P625L3908S13O0.box = b := Option.some.inj (sourceP625L3908S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0022.rowP625L3908S13O0 p w inside
  · subst k
    have same : P625L3908S14O0.box = b := Option.some.inj (sourceP625L3908S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0022.rowP625L3908S14O0 p w inside
  · subst k
    have same : P625L3908S15O0.box = b := Option.some.inj (sourceP625L3908S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0022.rowP625L3908S15O0 p w inside
  · subst k
    have same : P625L3908S16O0.box = b := Option.some.inj (sourceP625L3908S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0022.rowP625L3908S16O0 p w inside
  · subst k
    have same : P625L3908S17O0.box = b := Option.some.inj (sourceP625L3908S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0022.rowP625L3908S17O0 p w inside
  · subst k
    have same : P625L3908S18O0.box = b := Option.some.inj (sourceP625L3908S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0022.rowP625L3908S18O0 p w inside
  · subst k
    have same : P625L3908S19O0.box = b := Option.some.inj (sourceP625L3908S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0022.rowP625L3908S19O0 p w inside
  · subst k
    have same : P625L3910S0O0.box = b := Option.some.inj (sourceP625L3910S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0022.rowP625L3910S0O0 p w inside
  · subst k
    have same : P625L3910S2O0.box = b := Option.some.inj (sourceP625L3910S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0022.rowP625L3910S2O0 p w inside
  · subst k
    have same : P625L3910S4O0.box = b := Option.some.inj (sourceP625L3910S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0022.rowP625L3910S4O0 p w inside
  · subst k
    have same : P625L3910S10O0.box = b := Option.some.inj (sourceP625L3910S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0022.rowP625L3910S10O0 p w inside
  · subst k
    have same : P625L3910S11O0.box = b := Option.some.inj (sourceP625L3910S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0022.rowP625L3910S11O0 p w inside
  · subst k
    have same : P625L3910S12O0.box = b := Option.some.inj (sourceP625L3910S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0022.rowP625L3910S12O0 p w inside
  · subst k
    have same : P625L3958S3O0.box = b := Option.some.inj (sourceP625L3958S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0022.rowP625L3958S3O0 p w inside
  · subst k
    have same : P625L3958S4O0.box = b := Option.some.inj (sourceP625L3958S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0022.rowP625L3958S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0022
