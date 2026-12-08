import Cloud.Route.Crop.AppliedLinksPart0783Block0053
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0053
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,6706,29,0),P783L6706S29O0.box),((783,6764,0,0),P783L6764S0O0.box),((783,6764,1,0),P783L6764S1O0.box),((783,6764,2,0),P783L6764S2O0.box),((783,6764,3,0),P783L6764S3O0.box),((783,6764,4,0),P783L6764S4O0.box),((783,7177,0,0),P783L7177S0O0.box),((783,7177,4,0),P783L7177S4O0.box),((783,7177,5,0),P783L7177S5O0.box),((783,7177,6,0),P783L7177S6O0.box),((783,7177,7,0),P783L7177S7O0.box),((783,7177,9,0),P783L7177S9O0.box),((783,7177,11,0),P783L7177S11O0.box),((783,7177,12,0),P783L7177S12O0.box),((783,7177,13,0),P783L7177S13O0.box),((783,7177,14,0),P783L7177S14O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L6706S29O0 : source (783,6706,29,0) = some P783L6706S29O0.box := by decide +kernel
theorem sourceP783L6764S0O0 : source (783,6764,0,0) = some P783L6764S0O0.box := by decide +kernel
theorem sourceP783L6764S1O0 : source (783,6764,1,0) = some P783L6764S1O0.box := by decide +kernel
theorem sourceP783L6764S2O0 : source (783,6764,2,0) = some P783L6764S2O0.box := by decide +kernel
theorem sourceP783L6764S3O0 : source (783,6764,3,0) = some P783L6764S3O0.box := by decide +kernel
theorem sourceP783L6764S4O0 : source (783,6764,4,0) = some P783L6764S4O0.box := by decide +kernel
theorem sourceP783L7177S0O0 : source (783,7177,0,0) = some P783L7177S0O0.box := by decide +kernel
theorem sourceP783L7177S4O0 : source (783,7177,4,0) = some P783L7177S4O0.box := by decide +kernel
theorem sourceP783L7177S5O0 : source (783,7177,5,0) = some P783L7177S5O0.box := by decide +kernel
theorem sourceP783L7177S6O0 : source (783,7177,6,0) = some P783L7177S6O0.box := by decide +kernel
theorem sourceP783L7177S7O0 : source (783,7177,7,0) = some P783L7177S7O0.box := by decide +kernel
theorem sourceP783L7177S9O0 : source (783,7177,9,0) = some P783L7177S9O0.box := by decide +kernel
theorem sourceP783L7177S11O0 : source (783,7177,11,0) = some P783L7177S11O0.box := by decide +kernel
theorem sourceP783L7177S12O0 : source (783,7177,12,0) = some P783L7177S12O0.box := by decide +kernel
theorem sourceP783L7177S13O0 : source (783,7177,13,0) = some P783L7177S13O0.box := by decide +kernel
theorem sourceP783L7177S14O0 : source (783,7177,14,0) = some P783L7177S14O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,6706,29,0) ∨ k = (783,6764,0,0) ∨ k = (783,6764,1,0) ∨ k = (783,6764,2,0) ∨ k = (783,6764,3,0) ∨ k = (783,6764,4,0) ∨ k = (783,7177,0,0) ∨ k = (783,7177,4,0) ∨ k = (783,7177,5,0) ∨ k = (783,7177,6,0) ∨ k = (783,7177,7,0) ∨ k = (783,7177,9,0) ∨ k = (783,7177,11,0) ∨ k = (783,7177,12,0) ∨ k = (783,7177,13,0) ∨ k = (783,7177,14,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L6706S29O0.box = b := Option.some.inj (sourceP783L6706S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0053.rowP783L6706S29O0 p w inside
  · subst k
    have same : P783L6764S0O0.box = b := Option.some.inj (sourceP783L6764S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0053.rowP783L6764S0O0 p w inside
  · subst k
    have same : P783L6764S1O0.box = b := Option.some.inj (sourceP783L6764S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0053.rowP783L6764S1O0 p w inside
  · subst k
    have same : P783L6764S2O0.box = b := Option.some.inj (sourceP783L6764S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0053.rowP783L6764S2O0 p w inside
  · subst k
    have same : P783L6764S3O0.box = b := Option.some.inj (sourceP783L6764S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0053.rowP783L6764S3O0 p w inside
  · subst k
    have same : P783L6764S4O0.box = b := Option.some.inj (sourceP783L6764S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0053.rowP783L6764S4O0 p w inside
  · subst k
    have same : P783L7177S0O0.box = b := Option.some.inj (sourceP783L7177S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0053.rowP783L7177S0O0 p w inside
  · subst k
    have same : P783L7177S4O0.box = b := Option.some.inj (sourceP783L7177S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0053.rowP783L7177S4O0 p w inside
  · subst k
    have same : P783L7177S5O0.box = b := Option.some.inj (sourceP783L7177S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0053.rowP783L7177S5O0 p w inside
  · subst k
    have same : P783L7177S6O0.box = b := Option.some.inj (sourceP783L7177S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0053.rowP783L7177S6O0 p w inside
  · subst k
    have same : P783L7177S7O0.box = b := Option.some.inj (sourceP783L7177S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0053.rowP783L7177S7O0 p w inside
  · subst k
    have same : P783L7177S9O0.box = b := Option.some.inj (sourceP783L7177S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0053.rowP783L7177S9O0 p w inside
  · subst k
    have same : P783L7177S11O0.box = b := Option.some.inj (sourceP783L7177S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0053.rowP783L7177S11O0 p w inside
  · subst k
    have same : P783L7177S12O0.box = b := Option.some.inj (sourceP783L7177S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0053.rowP783L7177S12O0 p w inside
  · subst k
    have same : P783L7177S13O0.box = b := Option.some.inj (sourceP783L7177S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0053.rowP783L7177S13O0 p w inside
  · subst k
    have same : P783L7177S14O0.box = b := Option.some.inj (sourceP783L7177S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0053.rowP783L7177S14O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0053
