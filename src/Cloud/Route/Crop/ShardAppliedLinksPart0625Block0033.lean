import Cloud.Route.Crop.AppliedLinksPart0625Block0033
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0033
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,5149,19,0),P625L5149S19O0.box),((625,5149,20,0),P625L5149S20O0.box),((625,5149,21,0),P625L5149S21O0.box),((625,5149,22,0),P625L5149S22O0.box),((625,5149,23,0),P625L5149S23O0.box),((625,5151,0,0),P625L5151S0O0.box),((625,5151,1,0),P625L5151S1O0.box),((625,5151,2,0),P625L5151S2O0.box),((625,5151,3,0),P625L5151S3O0.box),((625,5151,4,0),P625L5151S4O0.box),((625,5151,5,0),P625L5151S5O0.box),((625,5151,6,0),P625L5151S6O0.box),((625,5151,7,0),P625L5151S7O0.box),((625,5170,2,0),P625L5170S2O0.box),((625,5170,3,0),P625L5170S3O0.box),((625,5178,0,0),P625L5178S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L5149S19O0 : source (625,5149,19,0) = some P625L5149S19O0.box := by decide +kernel
theorem sourceP625L5149S20O0 : source (625,5149,20,0) = some P625L5149S20O0.box := by decide +kernel
theorem sourceP625L5149S21O0 : source (625,5149,21,0) = some P625L5149S21O0.box := by decide +kernel
theorem sourceP625L5149S22O0 : source (625,5149,22,0) = some P625L5149S22O0.box := by decide +kernel
theorem sourceP625L5149S23O0 : source (625,5149,23,0) = some P625L5149S23O0.box := by decide +kernel
theorem sourceP625L5151S0O0 : source (625,5151,0,0) = some P625L5151S0O0.box := by decide +kernel
theorem sourceP625L5151S1O0 : source (625,5151,1,0) = some P625L5151S1O0.box := by decide +kernel
theorem sourceP625L5151S2O0 : source (625,5151,2,0) = some P625L5151S2O0.box := by decide +kernel
theorem sourceP625L5151S3O0 : source (625,5151,3,0) = some P625L5151S3O0.box := by decide +kernel
theorem sourceP625L5151S4O0 : source (625,5151,4,0) = some P625L5151S4O0.box := by decide +kernel
theorem sourceP625L5151S5O0 : source (625,5151,5,0) = some P625L5151S5O0.box := by decide +kernel
theorem sourceP625L5151S6O0 : source (625,5151,6,0) = some P625L5151S6O0.box := by decide +kernel
theorem sourceP625L5151S7O0 : source (625,5151,7,0) = some P625L5151S7O0.box := by decide +kernel
theorem sourceP625L5170S2O0 : source (625,5170,2,0) = some P625L5170S2O0.box := by decide +kernel
theorem sourceP625L5170S3O0 : source (625,5170,3,0) = some P625L5170S3O0.box := by decide +kernel
theorem sourceP625L5178S0O0 : source (625,5178,0,0) = some P625L5178S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,5149,19,0) ∨ k = (625,5149,20,0) ∨ k = (625,5149,21,0) ∨ k = (625,5149,22,0) ∨ k = (625,5149,23,0) ∨ k = (625,5151,0,0) ∨ k = (625,5151,1,0) ∨ k = (625,5151,2,0) ∨ k = (625,5151,3,0) ∨ k = (625,5151,4,0) ∨ k = (625,5151,5,0) ∨ k = (625,5151,6,0) ∨ k = (625,5151,7,0) ∨ k = (625,5170,2,0) ∨ k = (625,5170,3,0) ∨ k = (625,5178,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L5149S19O0.box = b := Option.some.inj (sourceP625L5149S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0033.rowP625L5149S19O0 p w inside
  · subst k
    have same : P625L5149S20O0.box = b := Option.some.inj (sourceP625L5149S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0033.rowP625L5149S20O0 p w inside
  · subst k
    have same : P625L5149S21O0.box = b := Option.some.inj (sourceP625L5149S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0033.rowP625L5149S21O0 p w inside
  · subst k
    have same : P625L5149S22O0.box = b := Option.some.inj (sourceP625L5149S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0033.rowP625L5149S22O0 p w inside
  · subst k
    have same : P625L5149S23O0.box = b := Option.some.inj (sourceP625L5149S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0033.rowP625L5149S23O0 p w inside
  · subst k
    have same : P625L5151S0O0.box = b := Option.some.inj (sourceP625L5151S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0033.rowP625L5151S0O0 p w inside
  · subst k
    have same : P625L5151S1O0.box = b := Option.some.inj (sourceP625L5151S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0033.rowP625L5151S1O0 p w inside
  · subst k
    have same : P625L5151S2O0.box = b := Option.some.inj (sourceP625L5151S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0033.rowP625L5151S2O0 p w inside
  · subst k
    have same : P625L5151S3O0.box = b := Option.some.inj (sourceP625L5151S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0033.rowP625L5151S3O0 p w inside
  · subst k
    have same : P625L5151S4O0.box = b := Option.some.inj (sourceP625L5151S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0033.rowP625L5151S4O0 p w inside
  · subst k
    have same : P625L5151S5O0.box = b := Option.some.inj (sourceP625L5151S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0033.rowP625L5151S5O0 p w inside
  · subst k
    have same : P625L5151S6O0.box = b := Option.some.inj (sourceP625L5151S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0033.rowP625L5151S6O0 p w inside
  · subst k
    have same : P625L5151S7O0.box = b := Option.some.inj (sourceP625L5151S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0033.rowP625L5151S7O0 p w inside
  · subst k
    have same : P625L5170S2O0.box = b := Option.some.inj (sourceP625L5170S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0033.rowP625L5170S2O0 p w inside
  · subst k
    have same : P625L5170S3O0.box = b := Option.some.inj (sourceP625L5170S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0033.rowP625L5170S3O0 p w inside
  · subst k
    have same : P625L5178S0O0.box = b := Option.some.inj (sourceP625L5178S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0033.rowP625L5178S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0033
