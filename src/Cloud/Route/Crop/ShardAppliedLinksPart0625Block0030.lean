import Cloud.Route.Crop.AppliedLinksPart0625Block0030
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0030
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,5065,2,0),P625L5065S2O0.box),((625,5065,3,0),P625L5065S3O0.box),((625,5065,4,0),P625L5065S4O0.box),((625,5065,5,0),P625L5065S5O0.box),((625,5112,1,0),P625L5112S1O0.box),((625,5112,4,0),P625L5112S4O0.box),((625,5112,7,0),P625L5112S7O0.box),((625,5112,11,0),P625L5112S11O0.box),((625,5115,2,0),P625L5115S2O0.box),((625,5115,3,0),P625L5115S3O0.box),((625,5115,6,0),P625L5115S6O0.box),((625,5127,1,0),P625L5127S1O0.box),((625,5127,2,0),P625L5127S2O0.box),((625,5127,3,0),P625L5127S3O0.box),((625,5127,4,0),P625L5127S4O0.box),((625,5127,5,0),P625L5127S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L5065S2O0 : source (625,5065,2,0) = some P625L5065S2O0.box := by decide +kernel
theorem sourceP625L5065S3O0 : source (625,5065,3,0) = some P625L5065S3O0.box := by decide +kernel
theorem sourceP625L5065S4O0 : source (625,5065,4,0) = some P625L5065S4O0.box := by decide +kernel
theorem sourceP625L5065S5O0 : source (625,5065,5,0) = some P625L5065S5O0.box := by decide +kernel
theorem sourceP625L5112S1O0 : source (625,5112,1,0) = some P625L5112S1O0.box := by decide +kernel
theorem sourceP625L5112S4O0 : source (625,5112,4,0) = some P625L5112S4O0.box := by decide +kernel
theorem sourceP625L5112S7O0 : source (625,5112,7,0) = some P625L5112S7O0.box := by decide +kernel
theorem sourceP625L5112S11O0 : source (625,5112,11,0) = some P625L5112S11O0.box := by decide +kernel
theorem sourceP625L5115S2O0 : source (625,5115,2,0) = some P625L5115S2O0.box := by decide +kernel
theorem sourceP625L5115S3O0 : source (625,5115,3,0) = some P625L5115S3O0.box := by decide +kernel
theorem sourceP625L5115S6O0 : source (625,5115,6,0) = some P625L5115S6O0.box := by decide +kernel
theorem sourceP625L5127S1O0 : source (625,5127,1,0) = some P625L5127S1O0.box := by decide +kernel
theorem sourceP625L5127S2O0 : source (625,5127,2,0) = some P625L5127S2O0.box := by decide +kernel
theorem sourceP625L5127S3O0 : source (625,5127,3,0) = some P625L5127S3O0.box := by decide +kernel
theorem sourceP625L5127S4O0 : source (625,5127,4,0) = some P625L5127S4O0.box := by decide +kernel
theorem sourceP625L5127S5O0 : source (625,5127,5,0) = some P625L5127S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,5065,2,0) ∨ k = (625,5065,3,0) ∨ k = (625,5065,4,0) ∨ k = (625,5065,5,0) ∨ k = (625,5112,1,0) ∨ k = (625,5112,4,0) ∨ k = (625,5112,7,0) ∨ k = (625,5112,11,0) ∨ k = (625,5115,2,0) ∨ k = (625,5115,3,0) ∨ k = (625,5115,6,0) ∨ k = (625,5127,1,0) ∨ k = (625,5127,2,0) ∨ k = (625,5127,3,0) ∨ k = (625,5127,4,0) ∨ k = (625,5127,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L5065S2O0.box = b := Option.some.inj (sourceP625L5065S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0030.rowP625L5065S2O0 p w inside
  · subst k
    have same : P625L5065S3O0.box = b := Option.some.inj (sourceP625L5065S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0030.rowP625L5065S3O0 p w inside
  · subst k
    have same : P625L5065S4O0.box = b := Option.some.inj (sourceP625L5065S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0030.rowP625L5065S4O0 p w inside
  · subst k
    have same : P625L5065S5O0.box = b := Option.some.inj (sourceP625L5065S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0030.rowP625L5065S5O0 p w inside
  · subst k
    have same : P625L5112S1O0.box = b := Option.some.inj (sourceP625L5112S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0030.rowP625L5112S1O0 p w inside
  · subst k
    have same : P625L5112S4O0.box = b := Option.some.inj (sourceP625L5112S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0030.rowP625L5112S4O0 p w inside
  · subst k
    have same : P625L5112S7O0.box = b := Option.some.inj (sourceP625L5112S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0030.rowP625L5112S7O0 p w inside
  · subst k
    have same : P625L5112S11O0.box = b := Option.some.inj (sourceP625L5112S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0030.rowP625L5112S11O0 p w inside
  · subst k
    have same : P625L5115S2O0.box = b := Option.some.inj (sourceP625L5115S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0030.rowP625L5115S2O0 p w inside
  · subst k
    have same : P625L5115S3O0.box = b := Option.some.inj (sourceP625L5115S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0030.rowP625L5115S3O0 p w inside
  · subst k
    have same : P625L5115S6O0.box = b := Option.some.inj (sourceP625L5115S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0030.rowP625L5115S6O0 p w inside
  · subst k
    have same : P625L5127S1O0.box = b := Option.some.inj (sourceP625L5127S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0030.rowP625L5127S1O0 p w inside
  · subst k
    have same : P625L5127S2O0.box = b := Option.some.inj (sourceP625L5127S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0030.rowP625L5127S2O0 p w inside
  · subst k
    have same : P625L5127S3O0.box = b := Option.some.inj (sourceP625L5127S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0030.rowP625L5127S3O0 p w inside
  · subst k
    have same : P625L5127S4O0.box = b := Option.some.inj (sourceP625L5127S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0030.rowP625L5127S4O0 p w inside
  · subst k
    have same : P625L5127S5O0.box = b := Option.some.inj (sourceP625L5127S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0030.rowP625L5127S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0030
