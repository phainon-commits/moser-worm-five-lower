import Cloud.Route.Crop.AppliedLinksPart0015Block0011
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0015Block0011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((15,4428,0,0),P15L4428S0O0.box),((15,4477,0,0),P15L4477S0O0.box),((15,4477,1,0),P15L4477S1O0.box),((15,4477,2,0),P15L4477S2O0.box),((15,4477,3,0),P15L4477S3O0.box),((15,4477,4,0),P15L4477S4O0.box),((15,4477,5,0),P15L4477S5O0.box),((15,4477,6,0),P15L4477S6O0.box),((15,4477,7,0),P15L4477S7O0.box),((15,4477,10,0),P15L4477S10O0.box),((15,4477,11,0),P15L4477S11O0.box),((15,4477,12,0),P15L4477S12O0.box),((15,4477,13,0),P15L4477S13O0.box),((15,4477,14,0),P15L4477S14O0.box),((15,4477,20,0),P15L4477S20O0.box),((15,4511,0,0),P15L4511S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP15L4428S0O0 : source (15,4428,0,0) = some P15L4428S0O0.box := by decide +kernel
theorem sourceP15L4477S0O0 : source (15,4477,0,0) = some P15L4477S0O0.box := by decide +kernel
theorem sourceP15L4477S1O0 : source (15,4477,1,0) = some P15L4477S1O0.box := by decide +kernel
theorem sourceP15L4477S2O0 : source (15,4477,2,0) = some P15L4477S2O0.box := by decide +kernel
theorem sourceP15L4477S3O0 : source (15,4477,3,0) = some P15L4477S3O0.box := by decide +kernel
theorem sourceP15L4477S4O0 : source (15,4477,4,0) = some P15L4477S4O0.box := by decide +kernel
theorem sourceP15L4477S5O0 : source (15,4477,5,0) = some P15L4477S5O0.box := by decide +kernel
theorem sourceP15L4477S6O0 : source (15,4477,6,0) = some P15L4477S6O0.box := by decide +kernel
theorem sourceP15L4477S7O0 : source (15,4477,7,0) = some P15L4477S7O0.box := by decide +kernel
theorem sourceP15L4477S10O0 : source (15,4477,10,0) = some P15L4477S10O0.box := by decide +kernel
theorem sourceP15L4477S11O0 : source (15,4477,11,0) = some P15L4477S11O0.box := by decide +kernel
theorem sourceP15L4477S12O0 : source (15,4477,12,0) = some P15L4477S12O0.box := by decide +kernel
theorem sourceP15L4477S13O0 : source (15,4477,13,0) = some P15L4477S13O0.box := by decide +kernel
theorem sourceP15L4477S14O0 : source (15,4477,14,0) = some P15L4477S14O0.box := by decide +kernel
theorem sourceP15L4477S20O0 : source (15,4477,20,0) = some P15L4477S20O0.box := by decide +kernel
theorem sourceP15L4511S0O0 : source (15,4511,0,0) = some P15L4511S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (15,4428,0,0) ∨ k = (15,4477,0,0) ∨ k = (15,4477,1,0) ∨ k = (15,4477,2,0) ∨ k = (15,4477,3,0) ∨ k = (15,4477,4,0) ∨ k = (15,4477,5,0) ∨ k = (15,4477,6,0) ∨ k = (15,4477,7,0) ∨ k = (15,4477,10,0) ∨ k = (15,4477,11,0) ∨ k = (15,4477,12,0) ∨ k = (15,4477,13,0) ∨ k = (15,4477,14,0) ∨ k = (15,4477,20,0) ∨ k = (15,4511,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0015.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P15L4428S0O0.box = b := Option.some.inj (sourceP15L4428S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0011.rowP15L4428S0O0 p w inside
  · subst k
    have same : P15L4477S0O0.box = b := Option.some.inj (sourceP15L4477S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0011.rowP15L4477S0O0 p w inside
  · subst k
    have same : P15L4477S1O0.box = b := Option.some.inj (sourceP15L4477S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0011.rowP15L4477S1O0 p w inside
  · subst k
    have same : P15L4477S2O0.box = b := Option.some.inj (sourceP15L4477S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0011.rowP15L4477S2O0 p w inside
  · subst k
    have same : P15L4477S3O0.box = b := Option.some.inj (sourceP15L4477S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0011.rowP15L4477S3O0 p w inside
  · subst k
    have same : P15L4477S4O0.box = b := Option.some.inj (sourceP15L4477S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0011.rowP15L4477S4O0 p w inside
  · subst k
    have same : P15L4477S5O0.box = b := Option.some.inj (sourceP15L4477S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0011.rowP15L4477S5O0 p w inside
  · subst k
    have same : P15L4477S6O0.box = b := Option.some.inj (sourceP15L4477S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0011.rowP15L4477S6O0 p w inside
  · subst k
    have same : P15L4477S7O0.box = b := Option.some.inj (sourceP15L4477S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0011.rowP15L4477S7O0 p w inside
  · subst k
    have same : P15L4477S10O0.box = b := Option.some.inj (sourceP15L4477S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0011.rowP15L4477S10O0 p w inside
  · subst k
    have same : P15L4477S11O0.box = b := Option.some.inj (sourceP15L4477S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0011.rowP15L4477S11O0 p w inside
  · subst k
    have same : P15L4477S12O0.box = b := Option.some.inj (sourceP15L4477S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0011.rowP15L4477S12O0 p w inside
  · subst k
    have same : P15L4477S13O0.box = b := Option.some.inj (sourceP15L4477S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0011.rowP15L4477S13O0 p w inside
  · subst k
    have same : P15L4477S14O0.box = b := Option.some.inj (sourceP15L4477S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0011.rowP15L4477S14O0 p w inside
  · subst k
    have same : P15L4477S20O0.box = b := Option.some.inj (sourceP15L4477S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0011.rowP15L4477S20O0 p w inside
  · subst k
    have same : P15L4511S0O0.box = b := Option.some.inj (sourceP15L4511S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0011.rowP15L4511S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0015Block0011
