import Cloud.Route.Crop.AppliedLinksPart0513Block0023
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0023
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,6797,1,0),P513L6797S1O0.box),((513,6801,0,0),P513L6801S0O0.box),((513,6801,1,0),P513L6801S1O0.box),((513,6809,1,0),P513L6809S1O0.box),((513,6810,0,0),P513L6810S0O0.box),((513,6817,0,0),P513L6817S0O0.box),((513,6818,0,0),P513L6818S0O0.box),((513,6820,0,0),P513L6820S0O0.box),((513,6820,1,0),P513L6820S1O0.box),((513,6823,0,0),P513L6823S0O0.box),((513,6825,0,0),P513L6825S0O0.box),((513,6829,0,0),P513L6829S0O0.box),((513,6834,1,0),P513L6834S1O0.box),((513,6846,0,0),P513L6846S0O0.box),((513,6854,2,0),P513L6854S2O0.box),((513,6859,0,0),P513L6859S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L6797S1O0 : source (513,6797,1,0) = some P513L6797S1O0.box := by decide +kernel
theorem sourceP513L6801S0O0 : source (513,6801,0,0) = some P513L6801S0O0.box := by decide +kernel
theorem sourceP513L6801S1O0 : source (513,6801,1,0) = some P513L6801S1O0.box := by decide +kernel
theorem sourceP513L6809S1O0 : source (513,6809,1,0) = some P513L6809S1O0.box := by decide +kernel
theorem sourceP513L6810S0O0 : source (513,6810,0,0) = some P513L6810S0O0.box := by decide +kernel
theorem sourceP513L6817S0O0 : source (513,6817,0,0) = some P513L6817S0O0.box := by decide +kernel
theorem sourceP513L6818S0O0 : source (513,6818,0,0) = some P513L6818S0O0.box := by decide +kernel
theorem sourceP513L6820S0O0 : source (513,6820,0,0) = some P513L6820S0O0.box := by decide +kernel
theorem sourceP513L6820S1O0 : source (513,6820,1,0) = some P513L6820S1O0.box := by decide +kernel
theorem sourceP513L6823S0O0 : source (513,6823,0,0) = some P513L6823S0O0.box := by decide +kernel
theorem sourceP513L6825S0O0 : source (513,6825,0,0) = some P513L6825S0O0.box := by decide +kernel
theorem sourceP513L6829S0O0 : source (513,6829,0,0) = some P513L6829S0O0.box := by decide +kernel
theorem sourceP513L6834S1O0 : source (513,6834,1,0) = some P513L6834S1O0.box := by decide +kernel
theorem sourceP513L6846S0O0 : source (513,6846,0,0) = some P513L6846S0O0.box := by decide +kernel
theorem sourceP513L6854S2O0 : source (513,6854,2,0) = some P513L6854S2O0.box := by decide +kernel
theorem sourceP513L6859S0O0 : source (513,6859,0,0) = some P513L6859S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,6797,1,0) ∨ k = (513,6801,0,0) ∨ k = (513,6801,1,0) ∨ k = (513,6809,1,0) ∨ k = (513,6810,0,0) ∨ k = (513,6817,0,0) ∨ k = (513,6818,0,0) ∨ k = (513,6820,0,0) ∨ k = (513,6820,1,0) ∨ k = (513,6823,0,0) ∨ k = (513,6825,0,0) ∨ k = (513,6829,0,0) ∨ k = (513,6834,1,0) ∨ k = (513,6846,0,0) ∨ k = (513,6854,2,0) ∨ k = (513,6859,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L6797S1O0.box = b := Option.some.inj (sourceP513L6797S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0023.rowP513L6797S1O0 p w inside
  · subst k
    have same : P513L6801S0O0.box = b := Option.some.inj (sourceP513L6801S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0023.rowP513L6801S0O0 p w inside
  · subst k
    have same : P513L6801S1O0.box = b := Option.some.inj (sourceP513L6801S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0023.rowP513L6801S1O0 p w inside
  · subst k
    have same : P513L6809S1O0.box = b := Option.some.inj (sourceP513L6809S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0023.rowP513L6809S1O0 p w inside
  · subst k
    have same : P513L6810S0O0.box = b := Option.some.inj (sourceP513L6810S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0023.rowP513L6810S0O0 p w inside
  · subst k
    have same : P513L6817S0O0.box = b := Option.some.inj (sourceP513L6817S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0023.rowP513L6817S0O0 p w inside
  · subst k
    have same : P513L6818S0O0.box = b := Option.some.inj (sourceP513L6818S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0023.rowP513L6818S0O0 p w inside
  · subst k
    have same : P513L6820S0O0.box = b := Option.some.inj (sourceP513L6820S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0023.rowP513L6820S0O0 p w inside
  · subst k
    have same : P513L6820S1O0.box = b := Option.some.inj (sourceP513L6820S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0023.rowP513L6820S1O0 p w inside
  · subst k
    have same : P513L6823S0O0.box = b := Option.some.inj (sourceP513L6823S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0023.rowP513L6823S0O0 p w inside
  · subst k
    have same : P513L6825S0O0.box = b := Option.some.inj (sourceP513L6825S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0023.rowP513L6825S0O0 p w inside
  · subst k
    have same : P513L6829S0O0.box = b := Option.some.inj (sourceP513L6829S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0023.rowP513L6829S0O0 p w inside
  · subst k
    have same : P513L6834S1O0.box = b := Option.some.inj (sourceP513L6834S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0023.rowP513L6834S1O0 p w inside
  · subst k
    have same : P513L6846S0O0.box = b := Option.some.inj (sourceP513L6846S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0023.rowP513L6846S0O0 p w inside
  · subst k
    have same : P513L6854S2O0.box = b := Option.some.inj (sourceP513L6854S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0023.rowP513L6854S2O0 p w inside
  · subst k
    have same : P513L6859S0O0.box = b := Option.some.inj (sourceP513L6859S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0023.rowP513L6859S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0023
