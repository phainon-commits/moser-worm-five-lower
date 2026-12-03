import Cloud.Route.Crop.AppliedLinksPart0651Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0651Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((651,319,7,0),P651L319S7O0.box),((651,324,0,0),P651L324S0O0.box),((651,324,1,0),P651L324S1O0.box),((651,324,2,0),P651L324S2O0.box),((651,324,4,0),P651L324S4O0.box),((651,324,5,0),P651L324S5O0.box),((651,324,6,0),P651L324S6O0.box),((651,324,7,0),P651L324S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP651L319S7O0 : source (651,319,7,0) = some P651L319S7O0.box := by decide +kernel
theorem sourceP651L324S0O0 : source (651,324,0,0) = some P651L324S0O0.box := by decide +kernel
theorem sourceP651L324S1O0 : source (651,324,1,0) = some P651L324S1O0.box := by decide +kernel
theorem sourceP651L324S2O0 : source (651,324,2,0) = some P651L324S2O0.box := by decide +kernel
theorem sourceP651L324S4O0 : source (651,324,4,0) = some P651L324S4O0.box := by decide +kernel
theorem sourceP651L324S5O0 : source (651,324,5,0) = some P651L324S5O0.box := by decide +kernel
theorem sourceP651L324S6O0 : source (651,324,6,0) = some P651L324S6O0.box := by decide +kernel
theorem sourceP651L324S7O0 : source (651,324,7,0) = some P651L324S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (651,319,7,0) ∨ k = (651,324,0,0) ∨ k = (651,324,1,0) ∨ k = (651,324,2,0) ∨ k = (651,324,4,0) ∨ k = (651,324,5,0) ∨ k = (651,324,6,0) ∨ k = (651,324,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0651.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · subst k
    have same : P651L319S7O0.box = b := Option.some.inj (sourceP651L319S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0002.rowP651L319S7O0 p w inside
  · subst k
    have same : P651L324S0O0.box = b := Option.some.inj (sourceP651L324S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0002.rowP651L324S0O0 p w inside
  · subst k
    have same : P651L324S1O0.box = b := Option.some.inj (sourceP651L324S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0002.rowP651L324S1O0 p w inside
  · subst k
    have same : P651L324S2O0.box = b := Option.some.inj (sourceP651L324S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0002.rowP651L324S2O0 p w inside
  · subst k
    have same : P651L324S4O0.box = b := Option.some.inj (sourceP651L324S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0002.rowP651L324S4O0 p w inside
  · subst k
    have same : P651L324S5O0.box = b := Option.some.inj (sourceP651L324S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0002.rowP651L324S5O0 p w inside
  · subst k
    have same : P651L324S6O0.box = b := Option.some.inj (sourceP651L324S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0002.rowP651L324S6O0 p w inside
  · subst k
    have same : P651L324S7O0.box = b := Option.some.inj (sourceP651L324S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0002.rowP651L324S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0651Block0002
