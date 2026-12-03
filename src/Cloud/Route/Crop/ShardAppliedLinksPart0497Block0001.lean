import Cloud.Route.Crop.AppliedLinksPart0497Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0497Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((497,434,7,0),P497L434S7O0.box),((497,434,8,0),P497L434S8O0.box),((497,434,9,0),P497L434S9O0.box),((497,434,10,0),P497L434S10O0.box),((497,434,11,0),P497L434S11O0.box),((497,435,1,0),P497L435S1O0.box),((497,435,2,0),P497L435S2O0.box),((497,435,3,0),P497L435S3O0.box),((497,435,4,0),P497L435S4O0.box),((497,435,5,0),P497L435S5O0.box),((497,435,6,0),P497L435S6O0.box),((497,435,7,0),P497L435S7O0.box),((497,435,8,0),P497L435S8O0.box),((497,435,9,0),P497L435S9O0.box),((497,435,10,0),P497L435S10O0.box),((497,435,11,0),P497L435S11O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP497L434S7O0 : source (497,434,7,0) = some P497L434S7O0.box := by decide +kernel
theorem sourceP497L434S8O0 : source (497,434,8,0) = some P497L434S8O0.box := by decide +kernel
theorem sourceP497L434S9O0 : source (497,434,9,0) = some P497L434S9O0.box := by decide +kernel
theorem sourceP497L434S10O0 : source (497,434,10,0) = some P497L434S10O0.box := by decide +kernel
theorem sourceP497L434S11O0 : source (497,434,11,0) = some P497L434S11O0.box := by decide +kernel
theorem sourceP497L435S1O0 : source (497,435,1,0) = some P497L435S1O0.box := by decide +kernel
theorem sourceP497L435S2O0 : source (497,435,2,0) = some P497L435S2O0.box := by decide +kernel
theorem sourceP497L435S3O0 : source (497,435,3,0) = some P497L435S3O0.box := by decide +kernel
theorem sourceP497L435S4O0 : source (497,435,4,0) = some P497L435S4O0.box := by decide +kernel
theorem sourceP497L435S5O0 : source (497,435,5,0) = some P497L435S5O0.box := by decide +kernel
theorem sourceP497L435S6O0 : source (497,435,6,0) = some P497L435S6O0.box := by decide +kernel
theorem sourceP497L435S7O0 : source (497,435,7,0) = some P497L435S7O0.box := by decide +kernel
theorem sourceP497L435S8O0 : source (497,435,8,0) = some P497L435S8O0.box := by decide +kernel
theorem sourceP497L435S9O0 : source (497,435,9,0) = some P497L435S9O0.box := by decide +kernel
theorem sourceP497L435S10O0 : source (497,435,10,0) = some P497L435S10O0.box := by decide +kernel
theorem sourceP497L435S11O0 : source (497,435,11,0) = some P497L435S11O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (497,434,7,0) ∨ k = (497,434,8,0) ∨ k = (497,434,9,0) ∨ k = (497,434,10,0) ∨ k = (497,434,11,0) ∨ k = (497,435,1,0) ∨ k = (497,435,2,0) ∨ k = (497,435,3,0) ∨ k = (497,435,4,0) ∨ k = (497,435,5,0) ∨ k = (497,435,6,0) ∨ k = (497,435,7,0) ∨ k = (497,435,8,0) ∨ k = (497,435,9,0) ∨ k = (497,435,10,0) ∨ k = (497,435,11,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0497.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P497L434S7O0.box = b := Option.some.inj (sourceP497L434S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0001.rowP497L434S7O0 p w inside
  · subst k
    have same : P497L434S8O0.box = b := Option.some.inj (sourceP497L434S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0001.rowP497L434S8O0 p w inside
  · subst k
    have same : P497L434S9O0.box = b := Option.some.inj (sourceP497L434S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0001.rowP497L434S9O0 p w inside
  · subst k
    have same : P497L434S10O0.box = b := Option.some.inj (sourceP497L434S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0001.rowP497L434S10O0 p w inside
  · subst k
    have same : P497L434S11O0.box = b := Option.some.inj (sourceP497L434S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0001.rowP497L434S11O0 p w inside
  · subst k
    have same : P497L435S1O0.box = b := Option.some.inj (sourceP497L435S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0001.rowP497L435S1O0 p w inside
  · subst k
    have same : P497L435S2O0.box = b := Option.some.inj (sourceP497L435S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0001.rowP497L435S2O0 p w inside
  · subst k
    have same : P497L435S3O0.box = b := Option.some.inj (sourceP497L435S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0001.rowP497L435S3O0 p w inside
  · subst k
    have same : P497L435S4O0.box = b := Option.some.inj (sourceP497L435S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0001.rowP497L435S4O0 p w inside
  · subst k
    have same : P497L435S5O0.box = b := Option.some.inj (sourceP497L435S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0001.rowP497L435S5O0 p w inside
  · subst k
    have same : P497L435S6O0.box = b := Option.some.inj (sourceP497L435S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0001.rowP497L435S6O0 p w inside
  · subst k
    have same : P497L435S7O0.box = b := Option.some.inj (sourceP497L435S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0001.rowP497L435S7O0 p w inside
  · subst k
    have same : P497L435S8O0.box = b := Option.some.inj (sourceP497L435S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0001.rowP497L435S8O0 p w inside
  · subst k
    have same : P497L435S9O0.box = b := Option.some.inj (sourceP497L435S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0001.rowP497L435S9O0 p w inside
  · subst k
    have same : P497L435S10O0.box = b := Option.some.inj (sourceP497L435S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0001.rowP497L435S10O0 p w inside
  · subst k
    have same : P497L435S11O0.box = b := Option.some.inj (sourceP497L435S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0001.rowP497L435S11O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0497Block0001
