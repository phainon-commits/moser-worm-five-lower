import Cloud.Route.Crop.AppliedLinksPart0625Block0062
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0062
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,9699,9,0),P625L9699S9O0.box),((625,9699,10,0),P625L9699S10O0.box),((625,9702,2,0),P625L9702S2O0.box),((625,9750,1,0),P625L9750S1O0.box),((625,9756,1,0),P625L9756S1O0.box),((625,9767,3,0),P625L9767S3O0.box),((625,9806,1,0),P625L9806S1O0.box),((625,9844,0,0),P625L9844S0O0.box),((625,9844,1,0),P625L9844S1O0.box),((625,9844,2,0),P625L9844S2O0.box),((625,9844,3,0),P625L9844S3O0.box),((625,9844,4,0),P625L9844S4O0.box),((625,9844,5,0),P625L9844S5O0.box),((625,9865,0,0),P625L9865S0O0.box),((625,9865,1,0),P625L9865S1O0.box),((625,9865,4,0),P625L9865S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L9699S9O0 : source (625,9699,9,0) = some P625L9699S9O0.box := by decide +kernel
theorem sourceP625L9699S10O0 : source (625,9699,10,0) = some P625L9699S10O0.box := by decide +kernel
theorem sourceP625L9702S2O0 : source (625,9702,2,0) = some P625L9702S2O0.box := by decide +kernel
theorem sourceP625L9750S1O0 : source (625,9750,1,0) = some P625L9750S1O0.box := by decide +kernel
theorem sourceP625L9756S1O0 : source (625,9756,1,0) = some P625L9756S1O0.box := by decide +kernel
theorem sourceP625L9767S3O0 : source (625,9767,3,0) = some P625L9767S3O0.box := by decide +kernel
theorem sourceP625L9806S1O0 : source (625,9806,1,0) = some P625L9806S1O0.box := by decide +kernel
theorem sourceP625L9844S0O0 : source (625,9844,0,0) = some P625L9844S0O0.box := by decide +kernel
theorem sourceP625L9844S1O0 : source (625,9844,1,0) = some P625L9844S1O0.box := by decide +kernel
theorem sourceP625L9844S2O0 : source (625,9844,2,0) = some P625L9844S2O0.box := by decide +kernel
theorem sourceP625L9844S3O0 : source (625,9844,3,0) = some P625L9844S3O0.box := by decide +kernel
theorem sourceP625L9844S4O0 : source (625,9844,4,0) = some P625L9844S4O0.box := by decide +kernel
theorem sourceP625L9844S5O0 : source (625,9844,5,0) = some P625L9844S5O0.box := by decide +kernel
theorem sourceP625L9865S0O0 : source (625,9865,0,0) = some P625L9865S0O0.box := by decide +kernel
theorem sourceP625L9865S1O0 : source (625,9865,1,0) = some P625L9865S1O0.box := by decide +kernel
theorem sourceP625L9865S4O0 : source (625,9865,4,0) = some P625L9865S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,9699,9,0) ∨ k = (625,9699,10,0) ∨ k = (625,9702,2,0) ∨ k = (625,9750,1,0) ∨ k = (625,9756,1,0) ∨ k = (625,9767,3,0) ∨ k = (625,9806,1,0) ∨ k = (625,9844,0,0) ∨ k = (625,9844,1,0) ∨ k = (625,9844,2,0) ∨ k = (625,9844,3,0) ∨ k = (625,9844,4,0) ∨ k = (625,9844,5,0) ∨ k = (625,9865,0,0) ∨ k = (625,9865,1,0) ∨ k = (625,9865,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L9699S9O0.box = b := Option.some.inj (sourceP625L9699S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0062.rowP625L9699S9O0 p w inside
  · subst k
    have same : P625L9699S10O0.box = b := Option.some.inj (sourceP625L9699S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0062.rowP625L9699S10O0 p w inside
  · subst k
    have same : P625L9702S2O0.box = b := Option.some.inj (sourceP625L9702S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0062.rowP625L9702S2O0 p w inside
  · subst k
    have same : P625L9750S1O0.box = b := Option.some.inj (sourceP625L9750S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0062.rowP625L9750S1O0 p w inside
  · subst k
    have same : P625L9756S1O0.box = b := Option.some.inj (sourceP625L9756S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0062.rowP625L9756S1O0 p w inside
  · subst k
    have same : P625L9767S3O0.box = b := Option.some.inj (sourceP625L9767S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0062.rowP625L9767S3O0 p w inside
  · subst k
    have same : P625L9806S1O0.box = b := Option.some.inj (sourceP625L9806S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0062.rowP625L9806S1O0 p w inside
  · subst k
    have same : P625L9844S0O0.box = b := Option.some.inj (sourceP625L9844S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0062.rowP625L9844S0O0 p w inside
  · subst k
    have same : P625L9844S1O0.box = b := Option.some.inj (sourceP625L9844S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0062.rowP625L9844S1O0 p w inside
  · subst k
    have same : P625L9844S2O0.box = b := Option.some.inj (sourceP625L9844S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0062.rowP625L9844S2O0 p w inside
  · subst k
    have same : P625L9844S3O0.box = b := Option.some.inj (sourceP625L9844S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0062.rowP625L9844S3O0 p w inside
  · subst k
    have same : P625L9844S4O0.box = b := Option.some.inj (sourceP625L9844S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0062.rowP625L9844S4O0 p w inside
  · subst k
    have same : P625L9844S5O0.box = b := Option.some.inj (sourceP625L9844S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0062.rowP625L9844S5O0 p w inside
  · subst k
    have same : P625L9865S0O0.box = b := Option.some.inj (sourceP625L9865S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0062.rowP625L9865S0O0 p w inside
  · subst k
    have same : P625L9865S1O0.box = b := Option.some.inj (sourceP625L9865S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0062.rowP625L9865S1O0 p w inside
  · subst k
    have same : P625L9865S4O0.box = b := Option.some.inj (sourceP625L9865S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0062.rowP625L9865S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0062
