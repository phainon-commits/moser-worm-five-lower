import Cloud.Route.Crop.AppliedLinksPart0225Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0225Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((225,284,2,0),P225L284S2O0.box),((225,284,4,0),P225L284S4O0.box),((225,284,5,0),P225L284S5O0.box),((225,284,6,0),P225L284S6O0.box),((225,284,7,0),P225L284S7O0.box),((225,294,0,0),P225L294S0O0.box),((225,308,0,0),P225L308S0O0.box),((225,314,0,0),P225L314S0O0.box),((225,314,1,0),P225L314S1O0.box),((225,314,2,0),P225L314S2O0.box),((225,319,0,0),P225L319S0O0.box),((225,319,1,0),P225L319S1O0.box),((225,319,2,0),P225L319S2O0.box),((225,319,3,0),P225L319S3O0.box),((225,319,4,0),P225L319S4O0.box),((225,319,5,0),P225L319S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP225L284S2O0 : source (225,284,2,0) = some P225L284S2O0.box := by decide +kernel
theorem sourceP225L284S4O0 : source (225,284,4,0) = some P225L284S4O0.box := by decide +kernel
theorem sourceP225L284S5O0 : source (225,284,5,0) = some P225L284S5O0.box := by decide +kernel
theorem sourceP225L284S6O0 : source (225,284,6,0) = some P225L284S6O0.box := by decide +kernel
theorem sourceP225L284S7O0 : source (225,284,7,0) = some P225L284S7O0.box := by decide +kernel
theorem sourceP225L294S0O0 : source (225,294,0,0) = some P225L294S0O0.box := by decide +kernel
theorem sourceP225L308S0O0 : source (225,308,0,0) = some P225L308S0O0.box := by decide +kernel
theorem sourceP225L314S0O0 : source (225,314,0,0) = some P225L314S0O0.box := by decide +kernel
theorem sourceP225L314S1O0 : source (225,314,1,0) = some P225L314S1O0.box := by decide +kernel
theorem sourceP225L314S2O0 : source (225,314,2,0) = some P225L314S2O0.box := by decide +kernel
theorem sourceP225L319S0O0 : source (225,319,0,0) = some P225L319S0O0.box := by decide +kernel
theorem sourceP225L319S1O0 : source (225,319,1,0) = some P225L319S1O0.box := by decide +kernel
theorem sourceP225L319S2O0 : source (225,319,2,0) = some P225L319S2O0.box := by decide +kernel
theorem sourceP225L319S3O0 : source (225,319,3,0) = some P225L319S3O0.box := by decide +kernel
theorem sourceP225L319S4O0 : source (225,319,4,0) = some P225L319S4O0.box := by decide +kernel
theorem sourceP225L319S5O0 : source (225,319,5,0) = some P225L319S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (225,284,2,0) ∨ k = (225,284,4,0) ∨ k = (225,284,5,0) ∨ k = (225,284,6,0) ∨ k = (225,284,7,0) ∨ k = (225,294,0,0) ∨ k = (225,308,0,0) ∨ k = (225,314,0,0) ∨ k = (225,314,1,0) ∨ k = (225,314,2,0) ∨ k = (225,319,0,0) ∨ k = (225,319,1,0) ∨ k = (225,319,2,0) ∨ k = (225,319,3,0) ∨ k = (225,319,4,0) ∨ k = (225,319,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0225.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P225L284S2O0.box = b := Option.some.inj (sourceP225L284S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0003.rowP225L284S2O0 p w inside
  · subst k
    have same : P225L284S4O0.box = b := Option.some.inj (sourceP225L284S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0003.rowP225L284S4O0 p w inside
  · subst k
    have same : P225L284S5O0.box = b := Option.some.inj (sourceP225L284S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0003.rowP225L284S5O0 p w inside
  · subst k
    have same : P225L284S6O0.box = b := Option.some.inj (sourceP225L284S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0003.rowP225L284S6O0 p w inside
  · subst k
    have same : P225L284S7O0.box = b := Option.some.inj (sourceP225L284S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0003.rowP225L284S7O0 p w inside
  · subst k
    have same : P225L294S0O0.box = b := Option.some.inj (sourceP225L294S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0003.rowP225L294S0O0 p w inside
  · subst k
    have same : P225L308S0O0.box = b := Option.some.inj (sourceP225L308S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0003.rowP225L308S0O0 p w inside
  · subst k
    have same : P225L314S0O0.box = b := Option.some.inj (sourceP225L314S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0003.rowP225L314S0O0 p w inside
  · subst k
    have same : P225L314S1O0.box = b := Option.some.inj (sourceP225L314S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0003.rowP225L314S1O0 p w inside
  · subst k
    have same : P225L314S2O0.box = b := Option.some.inj (sourceP225L314S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0003.rowP225L314S2O0 p w inside
  · subst k
    have same : P225L319S0O0.box = b := Option.some.inj (sourceP225L319S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0003.rowP225L319S0O0 p w inside
  · subst k
    have same : P225L319S1O0.box = b := Option.some.inj (sourceP225L319S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0003.rowP225L319S1O0 p w inside
  · subst k
    have same : P225L319S2O0.box = b := Option.some.inj (sourceP225L319S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0003.rowP225L319S2O0 p w inside
  · subst k
    have same : P225L319S3O0.box = b := Option.some.inj (sourceP225L319S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0003.rowP225L319S3O0 p w inside
  · subst k
    have same : P225L319S4O0.box = b := Option.some.inj (sourceP225L319S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0003.rowP225L319S4O0 p w inside
  · subst k
    have same : P225L319S5O0.box = b := Option.some.inj (sourceP225L319S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0003.rowP225L319S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0225Block0003
