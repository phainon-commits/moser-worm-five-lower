import Cloud.Route.Crop.AppliedLinksPart0625Block0038
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0038
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,5415,0,0),P625L5415S0O0.box),((625,5415,1,0),P625L5415S1O0.box),((625,5416,0,0),P625L5416S0O0.box),((625,5416,1,0),P625L5416S1O0.box),((625,5416,3,0),P625L5416S3O0.box),((625,5420,0,0),P625L5420S0O0.box),((625,5420,1,0),P625L5420S1O0.box),((625,5420,2,0),P625L5420S2O0.box),((625,5420,3,0),P625L5420S3O0.box),((625,5420,4,0),P625L5420S4O0.box),((625,5420,5,0),P625L5420S5O0.box),((625,5420,6,0),P625L5420S6O0.box),((625,5420,7,0),P625L5420S7O0.box),((625,5507,4,0),P625L5507S4O0.box),((625,5602,0,0),P625L5602S0O0.box),((625,5602,1,0),P625L5602S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L5415S0O0 : source (625,5415,0,0) = some P625L5415S0O0.box := by decide +kernel
theorem sourceP625L5415S1O0 : source (625,5415,1,0) = some P625L5415S1O0.box := by decide +kernel
theorem sourceP625L5416S0O0 : source (625,5416,0,0) = some P625L5416S0O0.box := by decide +kernel
theorem sourceP625L5416S1O0 : source (625,5416,1,0) = some P625L5416S1O0.box := by decide +kernel
theorem sourceP625L5416S3O0 : source (625,5416,3,0) = some P625L5416S3O0.box := by decide +kernel
theorem sourceP625L5420S0O0 : source (625,5420,0,0) = some P625L5420S0O0.box := by decide +kernel
theorem sourceP625L5420S1O0 : source (625,5420,1,0) = some P625L5420S1O0.box := by decide +kernel
theorem sourceP625L5420S2O0 : source (625,5420,2,0) = some P625L5420S2O0.box := by decide +kernel
theorem sourceP625L5420S3O0 : source (625,5420,3,0) = some P625L5420S3O0.box := by decide +kernel
theorem sourceP625L5420S4O0 : source (625,5420,4,0) = some P625L5420S4O0.box := by decide +kernel
theorem sourceP625L5420S5O0 : source (625,5420,5,0) = some P625L5420S5O0.box := by decide +kernel
theorem sourceP625L5420S6O0 : source (625,5420,6,0) = some P625L5420S6O0.box := by decide +kernel
theorem sourceP625L5420S7O0 : source (625,5420,7,0) = some P625L5420S7O0.box := by decide +kernel
theorem sourceP625L5507S4O0 : source (625,5507,4,0) = some P625L5507S4O0.box := by decide +kernel
theorem sourceP625L5602S0O0 : source (625,5602,0,0) = some P625L5602S0O0.box := by decide +kernel
theorem sourceP625L5602S1O0 : source (625,5602,1,0) = some P625L5602S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,5415,0,0) ∨ k = (625,5415,1,0) ∨ k = (625,5416,0,0) ∨ k = (625,5416,1,0) ∨ k = (625,5416,3,0) ∨ k = (625,5420,0,0) ∨ k = (625,5420,1,0) ∨ k = (625,5420,2,0) ∨ k = (625,5420,3,0) ∨ k = (625,5420,4,0) ∨ k = (625,5420,5,0) ∨ k = (625,5420,6,0) ∨ k = (625,5420,7,0) ∨ k = (625,5507,4,0) ∨ k = (625,5602,0,0) ∨ k = (625,5602,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L5415S0O0.box = b := Option.some.inj (sourceP625L5415S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0038.rowP625L5415S0O0 p w inside
  · subst k
    have same : P625L5415S1O0.box = b := Option.some.inj (sourceP625L5415S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0038.rowP625L5415S1O0 p w inside
  · subst k
    have same : P625L5416S0O0.box = b := Option.some.inj (sourceP625L5416S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0038.rowP625L5416S0O0 p w inside
  · subst k
    have same : P625L5416S1O0.box = b := Option.some.inj (sourceP625L5416S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0038.rowP625L5416S1O0 p w inside
  · subst k
    have same : P625L5416S3O0.box = b := Option.some.inj (sourceP625L5416S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0038.rowP625L5416S3O0 p w inside
  · subst k
    have same : P625L5420S0O0.box = b := Option.some.inj (sourceP625L5420S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0038.rowP625L5420S0O0 p w inside
  · subst k
    have same : P625L5420S1O0.box = b := Option.some.inj (sourceP625L5420S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0038.rowP625L5420S1O0 p w inside
  · subst k
    have same : P625L5420S2O0.box = b := Option.some.inj (sourceP625L5420S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0038.rowP625L5420S2O0 p w inside
  · subst k
    have same : P625L5420S3O0.box = b := Option.some.inj (sourceP625L5420S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0038.rowP625L5420S3O0 p w inside
  · subst k
    have same : P625L5420S4O0.box = b := Option.some.inj (sourceP625L5420S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0038.rowP625L5420S4O0 p w inside
  · subst k
    have same : P625L5420S5O0.box = b := Option.some.inj (sourceP625L5420S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0038.rowP625L5420S5O0 p w inside
  · subst k
    have same : P625L5420S6O0.box = b := Option.some.inj (sourceP625L5420S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0038.rowP625L5420S6O0 p w inside
  · subst k
    have same : P625L5420S7O0.box = b := Option.some.inj (sourceP625L5420S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0038.rowP625L5420S7O0 p w inside
  · subst k
    have same : P625L5507S4O0.box = b := Option.some.inj (sourceP625L5507S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0038.rowP625L5507S4O0 p w inside
  · subst k
    have same : P625L5602S0O0.box = b := Option.some.inj (sourceP625L5602S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0038.rowP625L5602S0O0 p w inside
  · subst k
    have same : P625L5602S1O0.box = b := Option.some.inj (sourceP625L5602S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0038.rowP625L5602S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0038
