import Cloud.Route.Crop.AppliedLinksPart0625Block0063
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0063
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,9865,5,0),P625L9865S5O0.box),((625,9865,11,0),P625L9865S11O0.box),((625,9875,3,0),P625L9875S3O0.box),((625,9897,0,0),P625L9897S0O0.box),((625,9897,1,0),P625L9897S1O0.box),((625,9897,4,0),P625L9897S4O0.box),((625,9904,1,0),P625L9904S1O0.box),((625,9904,2,0),P625L9904S2O0.box),((625,9904,3,0),P625L9904S3O0.box),((625,9904,7,0),P625L9904S7O0.box),((625,9904,8,0),P625L9904S8O0.box),((625,10678,0,0),P625L10678S0O0.box),((625,10754,2,0),P625L10754S2O0.box),((625,10756,6,0),P625L10756S6O0.box),((625,10847,1,0),P625L10847S1O0.box),((625,10847,2,0),P625L10847S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L9865S5O0 : source (625,9865,5,0) = some P625L9865S5O0.box := by decide +kernel
theorem sourceP625L9865S11O0 : source (625,9865,11,0) = some P625L9865S11O0.box := by decide +kernel
theorem sourceP625L9875S3O0 : source (625,9875,3,0) = some P625L9875S3O0.box := by decide +kernel
theorem sourceP625L9897S0O0 : source (625,9897,0,0) = some P625L9897S0O0.box := by decide +kernel
theorem sourceP625L9897S1O0 : source (625,9897,1,0) = some P625L9897S1O0.box := by decide +kernel
theorem sourceP625L9897S4O0 : source (625,9897,4,0) = some P625L9897S4O0.box := by decide +kernel
theorem sourceP625L9904S1O0 : source (625,9904,1,0) = some P625L9904S1O0.box := by decide +kernel
theorem sourceP625L9904S2O0 : source (625,9904,2,0) = some P625L9904S2O0.box := by decide +kernel
theorem sourceP625L9904S3O0 : source (625,9904,3,0) = some P625L9904S3O0.box := by decide +kernel
theorem sourceP625L9904S7O0 : source (625,9904,7,0) = some P625L9904S7O0.box := by decide +kernel
theorem sourceP625L9904S8O0 : source (625,9904,8,0) = some P625L9904S8O0.box := by decide +kernel
theorem sourceP625L10678S0O0 : source (625,10678,0,0) = some P625L10678S0O0.box := by decide +kernel
theorem sourceP625L10754S2O0 : source (625,10754,2,0) = some P625L10754S2O0.box := by decide +kernel
theorem sourceP625L10756S6O0 : source (625,10756,6,0) = some P625L10756S6O0.box := by decide +kernel
theorem sourceP625L10847S1O0 : source (625,10847,1,0) = some P625L10847S1O0.box := by decide +kernel
theorem sourceP625L10847S2O0 : source (625,10847,2,0) = some P625L10847S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,9865,5,0) ∨ k = (625,9865,11,0) ∨ k = (625,9875,3,0) ∨ k = (625,9897,0,0) ∨ k = (625,9897,1,0) ∨ k = (625,9897,4,0) ∨ k = (625,9904,1,0) ∨ k = (625,9904,2,0) ∨ k = (625,9904,3,0) ∨ k = (625,9904,7,0) ∨ k = (625,9904,8,0) ∨ k = (625,10678,0,0) ∨ k = (625,10754,2,0) ∨ k = (625,10756,6,0) ∨ k = (625,10847,1,0) ∨ k = (625,10847,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L9865S5O0.box = b := Option.some.inj (sourceP625L9865S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0063.rowP625L9865S5O0 p w inside
  · subst k
    have same : P625L9865S11O0.box = b := Option.some.inj (sourceP625L9865S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0063.rowP625L9865S11O0 p w inside
  · subst k
    have same : P625L9875S3O0.box = b := Option.some.inj (sourceP625L9875S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0063.rowP625L9875S3O0 p w inside
  · subst k
    have same : P625L9897S0O0.box = b := Option.some.inj (sourceP625L9897S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0063.rowP625L9897S0O0 p w inside
  · subst k
    have same : P625L9897S1O0.box = b := Option.some.inj (sourceP625L9897S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0063.rowP625L9897S1O0 p w inside
  · subst k
    have same : P625L9897S4O0.box = b := Option.some.inj (sourceP625L9897S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0063.rowP625L9897S4O0 p w inside
  · subst k
    have same : P625L9904S1O0.box = b := Option.some.inj (sourceP625L9904S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0063.rowP625L9904S1O0 p w inside
  · subst k
    have same : P625L9904S2O0.box = b := Option.some.inj (sourceP625L9904S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0063.rowP625L9904S2O0 p w inside
  · subst k
    have same : P625L9904S3O0.box = b := Option.some.inj (sourceP625L9904S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0063.rowP625L9904S3O0 p w inside
  · subst k
    have same : P625L9904S7O0.box = b := Option.some.inj (sourceP625L9904S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0063.rowP625L9904S7O0 p w inside
  · subst k
    have same : P625L9904S8O0.box = b := Option.some.inj (sourceP625L9904S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0063.rowP625L9904S8O0 p w inside
  · subst k
    have same : P625L10678S0O0.box = b := Option.some.inj (sourceP625L10678S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0063.rowP625L10678S0O0 p w inside
  · subst k
    have same : P625L10754S2O0.box = b := Option.some.inj (sourceP625L10754S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0063.rowP625L10754S2O0 p w inside
  · subst k
    have same : P625L10756S6O0.box = b := Option.some.inj (sourceP625L10756S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0063.rowP625L10756S6O0 p w inside
  · subst k
    have same : P625L10847S1O0.box = b := Option.some.inj (sourceP625L10847S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0063.rowP625L10847S1O0 p w inside
  · subst k
    have same : P625L10847S2O0.box = b := Option.some.inj (sourceP625L10847S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0063.rowP625L10847S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0063
