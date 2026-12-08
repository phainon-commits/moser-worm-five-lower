import Cloud.Route.Crop.AppliedLinksPart0625Block0019
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0019
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,3782,1,0),P625L3782S1O0.box),((625,3782,4,0),P625L3782S4O0.box),((625,3782,6,0),P625L3782S6O0.box),((625,3783,0,0),P625L3783S0O0.box),((625,3788,0,0),P625L3788S0O0.box),((625,3789,1,0),P625L3789S1O0.box),((625,3789,2,0),P625L3789S2O0.box),((625,3789,3,0),P625L3789S3O0.box),((625,3789,4,0),P625L3789S4O0.box),((625,3789,5,0),P625L3789S5O0.box),((625,3789,6,0),P625L3789S6O0.box),((625,3881,0,0),P625L3881S0O0.box),((625,3881,1,0),P625L3881S1O0.box),((625,3881,5,0),P625L3881S5O0.box),((625,3881,6,0),P625L3881S6O0.box),((625,3881,9,0),P625L3881S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L3782S1O0 : source (625,3782,1,0) = some P625L3782S1O0.box := by decide +kernel
theorem sourceP625L3782S4O0 : source (625,3782,4,0) = some P625L3782S4O0.box := by decide +kernel
theorem sourceP625L3782S6O0 : source (625,3782,6,0) = some P625L3782S6O0.box := by decide +kernel
theorem sourceP625L3783S0O0 : source (625,3783,0,0) = some P625L3783S0O0.box := by decide +kernel
theorem sourceP625L3788S0O0 : source (625,3788,0,0) = some P625L3788S0O0.box := by decide +kernel
theorem sourceP625L3789S1O0 : source (625,3789,1,0) = some P625L3789S1O0.box := by decide +kernel
theorem sourceP625L3789S2O0 : source (625,3789,2,0) = some P625L3789S2O0.box := by decide +kernel
theorem sourceP625L3789S3O0 : source (625,3789,3,0) = some P625L3789S3O0.box := by decide +kernel
theorem sourceP625L3789S4O0 : source (625,3789,4,0) = some P625L3789S4O0.box := by decide +kernel
theorem sourceP625L3789S5O0 : source (625,3789,5,0) = some P625L3789S5O0.box := by decide +kernel
theorem sourceP625L3789S6O0 : source (625,3789,6,0) = some P625L3789S6O0.box := by decide +kernel
theorem sourceP625L3881S0O0 : source (625,3881,0,0) = some P625L3881S0O0.box := by decide +kernel
theorem sourceP625L3881S1O0 : source (625,3881,1,0) = some P625L3881S1O0.box := by decide +kernel
theorem sourceP625L3881S5O0 : source (625,3881,5,0) = some P625L3881S5O0.box := by decide +kernel
theorem sourceP625L3881S6O0 : source (625,3881,6,0) = some P625L3881S6O0.box := by decide +kernel
theorem sourceP625L3881S9O0 : source (625,3881,9,0) = some P625L3881S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,3782,1,0) ∨ k = (625,3782,4,0) ∨ k = (625,3782,6,0) ∨ k = (625,3783,0,0) ∨ k = (625,3788,0,0) ∨ k = (625,3789,1,0) ∨ k = (625,3789,2,0) ∨ k = (625,3789,3,0) ∨ k = (625,3789,4,0) ∨ k = (625,3789,5,0) ∨ k = (625,3789,6,0) ∨ k = (625,3881,0,0) ∨ k = (625,3881,1,0) ∨ k = (625,3881,5,0) ∨ k = (625,3881,6,0) ∨ k = (625,3881,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L3782S1O0.box = b := Option.some.inj (sourceP625L3782S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0019.rowP625L3782S1O0 p w inside
  · subst k
    have same : P625L3782S4O0.box = b := Option.some.inj (sourceP625L3782S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0019.rowP625L3782S4O0 p w inside
  · subst k
    have same : P625L3782S6O0.box = b := Option.some.inj (sourceP625L3782S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0019.rowP625L3782S6O0 p w inside
  · subst k
    have same : P625L3783S0O0.box = b := Option.some.inj (sourceP625L3783S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0019.rowP625L3783S0O0 p w inside
  · subst k
    have same : P625L3788S0O0.box = b := Option.some.inj (sourceP625L3788S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0019.rowP625L3788S0O0 p w inside
  · subst k
    have same : P625L3789S1O0.box = b := Option.some.inj (sourceP625L3789S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0019.rowP625L3789S1O0 p w inside
  · subst k
    have same : P625L3789S2O0.box = b := Option.some.inj (sourceP625L3789S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0019.rowP625L3789S2O0 p w inside
  · subst k
    have same : P625L3789S3O0.box = b := Option.some.inj (sourceP625L3789S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0019.rowP625L3789S3O0 p w inside
  · subst k
    have same : P625L3789S4O0.box = b := Option.some.inj (sourceP625L3789S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0019.rowP625L3789S4O0 p w inside
  · subst k
    have same : P625L3789S5O0.box = b := Option.some.inj (sourceP625L3789S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0019.rowP625L3789S5O0 p w inside
  · subst k
    have same : P625L3789S6O0.box = b := Option.some.inj (sourceP625L3789S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0019.rowP625L3789S6O0 p w inside
  · subst k
    have same : P625L3881S0O0.box = b := Option.some.inj (sourceP625L3881S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0019.rowP625L3881S0O0 p w inside
  · subst k
    have same : P625L3881S1O0.box = b := Option.some.inj (sourceP625L3881S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0019.rowP625L3881S1O0 p w inside
  · subst k
    have same : P625L3881S5O0.box = b := Option.some.inj (sourceP625L3881S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0019.rowP625L3881S5O0 p w inside
  · subst k
    have same : P625L3881S6O0.box = b := Option.some.inj (sourceP625L3881S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0019.rowP625L3881S6O0 p w inside
  · subst k
    have same : P625L3881S9O0.box = b := Option.some.inj (sourceP625L3881S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0019.rowP625L3881S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0019
