import Cloud.Route.Crop.AppliedLinksPart0625Block0037
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0037
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,5218,8,0),P625L5218S8O0.box),((625,5218,9,0),P625L5218S9O0.box),((625,5218,10,0),P625L5218S10O0.box),((625,5283,3,0),P625L5283S3O0.box),((625,5284,1,0),P625L5284S1O0.box),((625,5287,3,0),P625L5287S3O0.box),((625,5287,5,0),P625L5287S5O0.box),((625,5287,6,0),P625L5287S6O0.box),((625,5287,7,0),P625L5287S7O0.box),((625,5287,8,0),P625L5287S8O0.box),((625,5287,9,0),P625L5287S9O0.box),((625,5290,1,0),P625L5290S1O0.box),((625,5291,0,0),P625L5291S0O0.box),((625,5398,0,0),P625L5398S0O0.box),((625,5404,4,0),P625L5404S4O0.box),((625,5405,2,0),P625L5405S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L5218S8O0 : source (625,5218,8,0) = some P625L5218S8O0.box := by decide +kernel
theorem sourceP625L5218S9O0 : source (625,5218,9,0) = some P625L5218S9O0.box := by decide +kernel
theorem sourceP625L5218S10O0 : source (625,5218,10,0) = some P625L5218S10O0.box := by decide +kernel
theorem sourceP625L5283S3O0 : source (625,5283,3,0) = some P625L5283S3O0.box := by decide +kernel
theorem sourceP625L5284S1O0 : source (625,5284,1,0) = some P625L5284S1O0.box := by decide +kernel
theorem sourceP625L5287S3O0 : source (625,5287,3,0) = some P625L5287S3O0.box := by decide +kernel
theorem sourceP625L5287S5O0 : source (625,5287,5,0) = some P625L5287S5O0.box := by decide +kernel
theorem sourceP625L5287S6O0 : source (625,5287,6,0) = some P625L5287S6O0.box := by decide +kernel
theorem sourceP625L5287S7O0 : source (625,5287,7,0) = some P625L5287S7O0.box := by decide +kernel
theorem sourceP625L5287S8O0 : source (625,5287,8,0) = some P625L5287S8O0.box := by decide +kernel
theorem sourceP625L5287S9O0 : source (625,5287,9,0) = some P625L5287S9O0.box := by decide +kernel
theorem sourceP625L5290S1O0 : source (625,5290,1,0) = some P625L5290S1O0.box := by decide +kernel
theorem sourceP625L5291S0O0 : source (625,5291,0,0) = some P625L5291S0O0.box := by decide +kernel
theorem sourceP625L5398S0O0 : source (625,5398,0,0) = some P625L5398S0O0.box := by decide +kernel
theorem sourceP625L5404S4O0 : source (625,5404,4,0) = some P625L5404S4O0.box := by decide +kernel
theorem sourceP625L5405S2O0 : source (625,5405,2,0) = some P625L5405S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,5218,8,0) ∨ k = (625,5218,9,0) ∨ k = (625,5218,10,0) ∨ k = (625,5283,3,0) ∨ k = (625,5284,1,0) ∨ k = (625,5287,3,0) ∨ k = (625,5287,5,0) ∨ k = (625,5287,6,0) ∨ k = (625,5287,7,0) ∨ k = (625,5287,8,0) ∨ k = (625,5287,9,0) ∨ k = (625,5290,1,0) ∨ k = (625,5291,0,0) ∨ k = (625,5398,0,0) ∨ k = (625,5404,4,0) ∨ k = (625,5405,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L5218S8O0.box = b := Option.some.inj (sourceP625L5218S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0037.rowP625L5218S8O0 p w inside
  · subst k
    have same : P625L5218S9O0.box = b := Option.some.inj (sourceP625L5218S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0037.rowP625L5218S9O0 p w inside
  · subst k
    have same : P625L5218S10O0.box = b := Option.some.inj (sourceP625L5218S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0037.rowP625L5218S10O0 p w inside
  · subst k
    have same : P625L5283S3O0.box = b := Option.some.inj (sourceP625L5283S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0037.rowP625L5283S3O0 p w inside
  · subst k
    have same : P625L5284S1O0.box = b := Option.some.inj (sourceP625L5284S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0037.rowP625L5284S1O0 p w inside
  · subst k
    have same : P625L5287S3O0.box = b := Option.some.inj (sourceP625L5287S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0037.rowP625L5287S3O0 p w inside
  · subst k
    have same : P625L5287S5O0.box = b := Option.some.inj (sourceP625L5287S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0037.rowP625L5287S5O0 p w inside
  · subst k
    have same : P625L5287S6O0.box = b := Option.some.inj (sourceP625L5287S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0037.rowP625L5287S6O0 p w inside
  · subst k
    have same : P625L5287S7O0.box = b := Option.some.inj (sourceP625L5287S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0037.rowP625L5287S7O0 p w inside
  · subst k
    have same : P625L5287S8O0.box = b := Option.some.inj (sourceP625L5287S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0037.rowP625L5287S8O0 p w inside
  · subst k
    have same : P625L5287S9O0.box = b := Option.some.inj (sourceP625L5287S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0037.rowP625L5287S9O0 p w inside
  · subst k
    have same : P625L5290S1O0.box = b := Option.some.inj (sourceP625L5290S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0037.rowP625L5290S1O0 p w inside
  · subst k
    have same : P625L5291S0O0.box = b := Option.some.inj (sourceP625L5291S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0037.rowP625L5291S0O0 p w inside
  · subst k
    have same : P625L5398S0O0.box = b := Option.some.inj (sourceP625L5398S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0037.rowP625L5398S0O0 p w inside
  · subst k
    have same : P625L5404S4O0.box = b := Option.some.inj (sourceP625L5404S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0037.rowP625L5404S4O0 p w inside
  · subst k
    have same : P625L5405S2O0.box = b := Option.some.inj (sourceP625L5405S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0037.rowP625L5405S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0037
