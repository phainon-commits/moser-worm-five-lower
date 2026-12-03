import Cloud.Route.Crop.AppliedLinksPart0651Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0651Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((651,316,5,0),P651L316S5O0.box),((651,316,7,0),P651L316S7O0.box),((651,316,8,0),P651L316S8O0.box),((651,316,9,0),P651L316S9O0.box),((651,316,10,0),P651L316S10O0.box),((651,317,0,0),P651L317S0O0.box),((651,317,2,0),P651L317S2O0.box),((651,317,3,0),P651L317S3O0.box),((651,317,4,0),P651L317S4O0.box),((651,317,5,0),P651L317S5O0.box),((651,319,0,0),P651L319S0O0.box),((651,319,1,0),P651L319S1O0.box),((651,319,2,0),P651L319S2O0.box),((651,319,4,0),P651L319S4O0.box),((651,319,5,0),P651L319S5O0.box),((651,319,6,0),P651L319S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP651L316S5O0 : source (651,316,5,0) = some P651L316S5O0.box := by decide +kernel
theorem sourceP651L316S7O0 : source (651,316,7,0) = some P651L316S7O0.box := by decide +kernel
theorem sourceP651L316S8O0 : source (651,316,8,0) = some P651L316S8O0.box := by decide +kernel
theorem sourceP651L316S9O0 : source (651,316,9,0) = some P651L316S9O0.box := by decide +kernel
theorem sourceP651L316S10O0 : source (651,316,10,0) = some P651L316S10O0.box := by decide +kernel
theorem sourceP651L317S0O0 : source (651,317,0,0) = some P651L317S0O0.box := by decide +kernel
theorem sourceP651L317S2O0 : source (651,317,2,0) = some P651L317S2O0.box := by decide +kernel
theorem sourceP651L317S3O0 : source (651,317,3,0) = some P651L317S3O0.box := by decide +kernel
theorem sourceP651L317S4O0 : source (651,317,4,0) = some P651L317S4O0.box := by decide +kernel
theorem sourceP651L317S5O0 : source (651,317,5,0) = some P651L317S5O0.box := by decide +kernel
theorem sourceP651L319S0O0 : source (651,319,0,0) = some P651L319S0O0.box := by decide +kernel
theorem sourceP651L319S1O0 : source (651,319,1,0) = some P651L319S1O0.box := by decide +kernel
theorem sourceP651L319S2O0 : source (651,319,2,0) = some P651L319S2O0.box := by decide +kernel
theorem sourceP651L319S4O0 : source (651,319,4,0) = some P651L319S4O0.box := by decide +kernel
theorem sourceP651L319S5O0 : source (651,319,5,0) = some P651L319S5O0.box := by decide +kernel
theorem sourceP651L319S6O0 : source (651,319,6,0) = some P651L319S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (651,316,5,0) ∨ k = (651,316,7,0) ∨ k = (651,316,8,0) ∨ k = (651,316,9,0) ∨ k = (651,316,10,0) ∨ k = (651,317,0,0) ∨ k = (651,317,2,0) ∨ k = (651,317,3,0) ∨ k = (651,317,4,0) ∨ k = (651,317,5,0) ∨ k = (651,319,0,0) ∨ k = (651,319,1,0) ∨ k = (651,319,2,0) ∨ k = (651,319,4,0) ∨ k = (651,319,5,0) ∨ k = (651,319,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0651.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P651L316S5O0.box = b := Option.some.inj (sourceP651L316S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0001.rowP651L316S5O0 p w inside
  · subst k
    have same : P651L316S7O0.box = b := Option.some.inj (sourceP651L316S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0001.rowP651L316S7O0 p w inside
  · subst k
    have same : P651L316S8O0.box = b := Option.some.inj (sourceP651L316S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0001.rowP651L316S8O0 p w inside
  · subst k
    have same : P651L316S9O0.box = b := Option.some.inj (sourceP651L316S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0001.rowP651L316S9O0 p w inside
  · subst k
    have same : P651L316S10O0.box = b := Option.some.inj (sourceP651L316S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0001.rowP651L316S10O0 p w inside
  · subst k
    have same : P651L317S0O0.box = b := Option.some.inj (sourceP651L317S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0001.rowP651L317S0O0 p w inside
  · subst k
    have same : P651L317S2O0.box = b := Option.some.inj (sourceP651L317S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0001.rowP651L317S2O0 p w inside
  · subst k
    have same : P651L317S3O0.box = b := Option.some.inj (sourceP651L317S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0001.rowP651L317S3O0 p w inside
  · subst k
    have same : P651L317S4O0.box = b := Option.some.inj (sourceP651L317S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0001.rowP651L317S4O0 p w inside
  · subst k
    have same : P651L317S5O0.box = b := Option.some.inj (sourceP651L317S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0001.rowP651L317S5O0 p w inside
  · subst k
    have same : P651L319S0O0.box = b := Option.some.inj (sourceP651L319S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0001.rowP651L319S0O0 p w inside
  · subst k
    have same : P651L319S1O0.box = b := Option.some.inj (sourceP651L319S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0001.rowP651L319S1O0 p w inside
  · subst k
    have same : P651L319S2O0.box = b := Option.some.inj (sourceP651L319S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0001.rowP651L319S2O0 p w inside
  · subst k
    have same : P651L319S4O0.box = b := Option.some.inj (sourceP651L319S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0001.rowP651L319S4O0 p w inside
  · subst k
    have same : P651L319S5O0.box = b := Option.some.inj (sourceP651L319S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0001.rowP651L319S5O0 p w inside
  · subst k
    have same : P651L319S6O0.box = b := Option.some.inj (sourceP651L319S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0001.rowP651L319S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0651Block0001
