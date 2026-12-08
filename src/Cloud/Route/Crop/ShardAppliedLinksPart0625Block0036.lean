import Cloud.Route.Crop.AppliedLinksPart0625Block0036
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0036
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,5215,2,0),P625L5215S2O0.box),((625,5215,3,0),P625L5215S3O0.box),((625,5215,4,0),P625L5215S4O0.box),((625,5215,5,0),P625L5215S5O0.box),((625,5215,6,0),P625L5215S6O0.box),((625,5215,7,0),P625L5215S7O0.box),((625,5215,8,0),P625L5215S8O0.box),((625,5215,9,0),P625L5215S9O0.box),((625,5218,0,0),P625L5218S0O0.box),((625,5218,1,0),P625L5218S1O0.box),((625,5218,2,0),P625L5218S2O0.box),((625,5218,3,0),P625L5218S3O0.box),((625,5218,4,0),P625L5218S4O0.box),((625,5218,5,0),P625L5218S5O0.box),((625,5218,6,0),P625L5218S6O0.box),((625,5218,7,0),P625L5218S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L5215S2O0 : source (625,5215,2,0) = some P625L5215S2O0.box := by decide +kernel
theorem sourceP625L5215S3O0 : source (625,5215,3,0) = some P625L5215S3O0.box := by decide +kernel
theorem sourceP625L5215S4O0 : source (625,5215,4,0) = some P625L5215S4O0.box := by decide +kernel
theorem sourceP625L5215S5O0 : source (625,5215,5,0) = some P625L5215S5O0.box := by decide +kernel
theorem sourceP625L5215S6O0 : source (625,5215,6,0) = some P625L5215S6O0.box := by decide +kernel
theorem sourceP625L5215S7O0 : source (625,5215,7,0) = some P625L5215S7O0.box := by decide +kernel
theorem sourceP625L5215S8O0 : source (625,5215,8,0) = some P625L5215S8O0.box := by decide +kernel
theorem sourceP625L5215S9O0 : source (625,5215,9,0) = some P625L5215S9O0.box := by decide +kernel
theorem sourceP625L5218S0O0 : source (625,5218,0,0) = some P625L5218S0O0.box := by decide +kernel
theorem sourceP625L5218S1O0 : source (625,5218,1,0) = some P625L5218S1O0.box := by decide +kernel
theorem sourceP625L5218S2O0 : source (625,5218,2,0) = some P625L5218S2O0.box := by decide +kernel
theorem sourceP625L5218S3O0 : source (625,5218,3,0) = some P625L5218S3O0.box := by decide +kernel
theorem sourceP625L5218S4O0 : source (625,5218,4,0) = some P625L5218S4O0.box := by decide +kernel
theorem sourceP625L5218S5O0 : source (625,5218,5,0) = some P625L5218S5O0.box := by decide +kernel
theorem sourceP625L5218S6O0 : source (625,5218,6,0) = some P625L5218S6O0.box := by decide +kernel
theorem sourceP625L5218S7O0 : source (625,5218,7,0) = some P625L5218S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,5215,2,0) ∨ k = (625,5215,3,0) ∨ k = (625,5215,4,0) ∨ k = (625,5215,5,0) ∨ k = (625,5215,6,0) ∨ k = (625,5215,7,0) ∨ k = (625,5215,8,0) ∨ k = (625,5215,9,0) ∨ k = (625,5218,0,0) ∨ k = (625,5218,1,0) ∨ k = (625,5218,2,0) ∨ k = (625,5218,3,0) ∨ k = (625,5218,4,0) ∨ k = (625,5218,5,0) ∨ k = (625,5218,6,0) ∨ k = (625,5218,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L5215S2O0.box = b := Option.some.inj (sourceP625L5215S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0036.rowP625L5215S2O0 p w inside
  · subst k
    have same : P625L5215S3O0.box = b := Option.some.inj (sourceP625L5215S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0036.rowP625L5215S3O0 p w inside
  · subst k
    have same : P625L5215S4O0.box = b := Option.some.inj (sourceP625L5215S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0036.rowP625L5215S4O0 p w inside
  · subst k
    have same : P625L5215S5O0.box = b := Option.some.inj (sourceP625L5215S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0036.rowP625L5215S5O0 p w inside
  · subst k
    have same : P625L5215S6O0.box = b := Option.some.inj (sourceP625L5215S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0036.rowP625L5215S6O0 p w inside
  · subst k
    have same : P625L5215S7O0.box = b := Option.some.inj (sourceP625L5215S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0036.rowP625L5215S7O0 p w inside
  · subst k
    have same : P625L5215S8O0.box = b := Option.some.inj (sourceP625L5215S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0036.rowP625L5215S8O0 p w inside
  · subst k
    have same : P625L5215S9O0.box = b := Option.some.inj (sourceP625L5215S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0036.rowP625L5215S9O0 p w inside
  · subst k
    have same : P625L5218S0O0.box = b := Option.some.inj (sourceP625L5218S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0036.rowP625L5218S0O0 p w inside
  · subst k
    have same : P625L5218S1O0.box = b := Option.some.inj (sourceP625L5218S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0036.rowP625L5218S1O0 p w inside
  · subst k
    have same : P625L5218S2O0.box = b := Option.some.inj (sourceP625L5218S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0036.rowP625L5218S2O0 p w inside
  · subst k
    have same : P625L5218S3O0.box = b := Option.some.inj (sourceP625L5218S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0036.rowP625L5218S3O0 p w inside
  · subst k
    have same : P625L5218S4O0.box = b := Option.some.inj (sourceP625L5218S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0036.rowP625L5218S4O0 p w inside
  · subst k
    have same : P625L5218S5O0.box = b := Option.some.inj (sourceP625L5218S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0036.rowP625L5218S5O0 p w inside
  · subst k
    have same : P625L5218S6O0.box = b := Option.some.inj (sourceP625L5218S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0036.rowP625L5218S6O0 p w inside
  · subst k
    have same : P625L5218S7O0.box = b := Option.some.inj (sourceP625L5218S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0036.rowP625L5218S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0036
