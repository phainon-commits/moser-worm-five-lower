import Cloud.Route.Crop.AppliedLinksPart0366Block0013
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0366Block0013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((366,11004,10,0),P366L11004S10O0.box),((366,11006,0,0),P366L11006S0O0.box),((366,11006,1,0),P366L11006S1O0.box),((366,11006,6,0),P366L11006S6O0.box),((366,11008,4,0),P366L11008S4O0.box),((366,11008,5,0),P366L11008S5O0.box),((366,11008,6,0),P366L11008S6O0.box),((366,11010,1,0),P366L11010S1O0.box),((366,11010,2,0),P366L11010S2O0.box),((366,11010,4,0),P366L11010S4O0.box),((366,11010,5,0),P366L11010S5O0.box),((366,11010,6,0),P366L11010S6O0.box),((366,11010,7,0),P366L11010S7O0.box),((366,11010,8,0),P366L11010S8O0.box),((366,11010,9,0),P366L11010S9O0.box),((366,11010,10,0),P366L11010S10O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP366L11004S10O0 : source (366,11004,10,0) = some P366L11004S10O0.box := by decide +kernel
theorem sourceP366L11006S0O0 : source (366,11006,0,0) = some P366L11006S0O0.box := by decide +kernel
theorem sourceP366L11006S1O0 : source (366,11006,1,0) = some P366L11006S1O0.box := by decide +kernel
theorem sourceP366L11006S6O0 : source (366,11006,6,0) = some P366L11006S6O0.box := by decide +kernel
theorem sourceP366L11008S4O0 : source (366,11008,4,0) = some P366L11008S4O0.box := by decide +kernel
theorem sourceP366L11008S5O0 : source (366,11008,5,0) = some P366L11008S5O0.box := by decide +kernel
theorem sourceP366L11008S6O0 : source (366,11008,6,0) = some P366L11008S6O0.box := by decide +kernel
theorem sourceP366L11010S1O0 : source (366,11010,1,0) = some P366L11010S1O0.box := by decide +kernel
theorem sourceP366L11010S2O0 : source (366,11010,2,0) = some P366L11010S2O0.box := by decide +kernel
theorem sourceP366L11010S4O0 : source (366,11010,4,0) = some P366L11010S4O0.box := by decide +kernel
theorem sourceP366L11010S5O0 : source (366,11010,5,0) = some P366L11010S5O0.box := by decide +kernel
theorem sourceP366L11010S6O0 : source (366,11010,6,0) = some P366L11010S6O0.box := by decide +kernel
theorem sourceP366L11010S7O0 : source (366,11010,7,0) = some P366L11010S7O0.box := by decide +kernel
theorem sourceP366L11010S8O0 : source (366,11010,8,0) = some P366L11010S8O0.box := by decide +kernel
theorem sourceP366L11010S9O0 : source (366,11010,9,0) = some P366L11010S9O0.box := by decide +kernel
theorem sourceP366L11010S10O0 : source (366,11010,10,0) = some P366L11010S10O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (366,11004,10,0) ∨ k = (366,11006,0,0) ∨ k = (366,11006,1,0) ∨ k = (366,11006,6,0) ∨ k = (366,11008,4,0) ∨ k = (366,11008,5,0) ∨ k = (366,11008,6,0) ∨ k = (366,11010,1,0) ∨ k = (366,11010,2,0) ∨ k = (366,11010,4,0) ∨ k = (366,11010,5,0) ∨ k = (366,11010,6,0) ∨ k = (366,11010,7,0) ∨ k = (366,11010,8,0) ∨ k = (366,11010,9,0) ∨ k = (366,11010,10,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0366.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P366L11004S10O0.box = b := Option.some.inj (sourceP366L11004S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0013.rowP366L11004S10O0 p w inside
  · subst k
    have same : P366L11006S0O0.box = b := Option.some.inj (sourceP366L11006S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0013.rowP366L11006S0O0 p w inside
  · subst k
    have same : P366L11006S1O0.box = b := Option.some.inj (sourceP366L11006S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0013.rowP366L11006S1O0 p w inside
  · subst k
    have same : P366L11006S6O0.box = b := Option.some.inj (sourceP366L11006S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0013.rowP366L11006S6O0 p w inside
  · subst k
    have same : P366L11008S4O0.box = b := Option.some.inj (sourceP366L11008S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0013.rowP366L11008S4O0 p w inside
  · subst k
    have same : P366L11008S5O0.box = b := Option.some.inj (sourceP366L11008S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0013.rowP366L11008S5O0 p w inside
  · subst k
    have same : P366L11008S6O0.box = b := Option.some.inj (sourceP366L11008S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0013.rowP366L11008S6O0 p w inside
  · subst k
    have same : P366L11010S1O0.box = b := Option.some.inj (sourceP366L11010S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0013.rowP366L11010S1O0 p w inside
  · subst k
    have same : P366L11010S2O0.box = b := Option.some.inj (sourceP366L11010S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0013.rowP366L11010S2O0 p w inside
  · subst k
    have same : P366L11010S4O0.box = b := Option.some.inj (sourceP366L11010S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0013.rowP366L11010S4O0 p w inside
  · subst k
    have same : P366L11010S5O0.box = b := Option.some.inj (sourceP366L11010S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0013.rowP366L11010S5O0 p w inside
  · subst k
    have same : P366L11010S6O0.box = b := Option.some.inj (sourceP366L11010S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0013.rowP366L11010S6O0 p w inside
  · subst k
    have same : P366L11010S7O0.box = b := Option.some.inj (sourceP366L11010S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0013.rowP366L11010S7O0 p w inside
  · subst k
    have same : P366L11010S8O0.box = b := Option.some.inj (sourceP366L11010S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0013.rowP366L11010S8O0 p w inside
  · subst k
    have same : P366L11010S9O0.box = b := Option.some.inj (sourceP366L11010S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0013.rowP366L11010S9O0 p w inside
  · subst k
    have same : P366L11010S10O0.box = b := Option.some.inj (sourceP366L11010S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0013.rowP366L11010S10O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0366Block0013
