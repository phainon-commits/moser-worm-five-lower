import Cloud.Route.Crop.AppliedLinksPart0015Block0013
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0015Block0013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((15,4534,6,0),P15L4534S6O0.box),((15,4543,0,0),P15L4543S0O0.box),((15,4543,1,0),P15L4543S1O0.box),((15,4543,2,0),P15L4543S2O0.box),((15,4543,3,0),P15L4543S3O0.box),((15,4543,4,0),P15L4543S4O0.box),((15,4543,5,0),P15L4543S5O0.box),((15,4543,6,0),P15L4543S6O0.box),((15,4980,0,0),P15L4980S0O0.box),((15,4980,2,0),P15L4980S2O0.box),((15,6148,0,0),P15L6148S0O0.box),((15,6148,1,0),P15L6148S1O0.box),((15,6148,2,0),P15L6148S2O0.box),((15,6148,3,0),P15L6148S3O0.box),((15,6148,4,0),P15L6148S4O0.box),((15,6148,5,0),P15L6148S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP15L4534S6O0 : source (15,4534,6,0) = some P15L4534S6O0.box := by decide +kernel
theorem sourceP15L4543S0O0 : source (15,4543,0,0) = some P15L4543S0O0.box := by decide +kernel
theorem sourceP15L4543S1O0 : source (15,4543,1,0) = some P15L4543S1O0.box := by decide +kernel
theorem sourceP15L4543S2O0 : source (15,4543,2,0) = some P15L4543S2O0.box := by decide +kernel
theorem sourceP15L4543S3O0 : source (15,4543,3,0) = some P15L4543S3O0.box := by decide +kernel
theorem sourceP15L4543S4O0 : source (15,4543,4,0) = some P15L4543S4O0.box := by decide +kernel
theorem sourceP15L4543S5O0 : source (15,4543,5,0) = some P15L4543S5O0.box := by decide +kernel
theorem sourceP15L4543S6O0 : source (15,4543,6,0) = some P15L4543S6O0.box := by decide +kernel
theorem sourceP15L4980S0O0 : source (15,4980,0,0) = some P15L4980S0O0.box := by decide +kernel
theorem sourceP15L4980S2O0 : source (15,4980,2,0) = some P15L4980S2O0.box := by decide +kernel
theorem sourceP15L6148S0O0 : source (15,6148,0,0) = some P15L6148S0O0.box := by decide +kernel
theorem sourceP15L6148S1O0 : source (15,6148,1,0) = some P15L6148S1O0.box := by decide +kernel
theorem sourceP15L6148S2O0 : source (15,6148,2,0) = some P15L6148S2O0.box := by decide +kernel
theorem sourceP15L6148S3O0 : source (15,6148,3,0) = some P15L6148S3O0.box := by decide +kernel
theorem sourceP15L6148S4O0 : source (15,6148,4,0) = some P15L6148S4O0.box := by decide +kernel
theorem sourceP15L6148S5O0 : source (15,6148,5,0) = some P15L6148S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (15,4534,6,0) ∨ k = (15,4543,0,0) ∨ k = (15,4543,1,0) ∨ k = (15,4543,2,0) ∨ k = (15,4543,3,0) ∨ k = (15,4543,4,0) ∨ k = (15,4543,5,0) ∨ k = (15,4543,6,0) ∨ k = (15,4980,0,0) ∨ k = (15,4980,2,0) ∨ k = (15,6148,0,0) ∨ k = (15,6148,1,0) ∨ k = (15,6148,2,0) ∨ k = (15,6148,3,0) ∨ k = (15,6148,4,0) ∨ k = (15,6148,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0015.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P15L4534S6O0.box = b := Option.some.inj (sourceP15L4534S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0013.rowP15L4534S6O0 p w inside
  · subst k
    have same : P15L4543S0O0.box = b := Option.some.inj (sourceP15L4543S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0013.rowP15L4543S0O0 p w inside
  · subst k
    have same : P15L4543S1O0.box = b := Option.some.inj (sourceP15L4543S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0013.rowP15L4543S1O0 p w inside
  · subst k
    have same : P15L4543S2O0.box = b := Option.some.inj (sourceP15L4543S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0013.rowP15L4543S2O0 p w inside
  · subst k
    have same : P15L4543S3O0.box = b := Option.some.inj (sourceP15L4543S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0013.rowP15L4543S3O0 p w inside
  · subst k
    have same : P15L4543S4O0.box = b := Option.some.inj (sourceP15L4543S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0013.rowP15L4543S4O0 p w inside
  · subst k
    have same : P15L4543S5O0.box = b := Option.some.inj (sourceP15L4543S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0013.rowP15L4543S5O0 p w inside
  · subst k
    have same : P15L4543S6O0.box = b := Option.some.inj (sourceP15L4543S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0013.rowP15L4543S6O0 p w inside
  · subst k
    have same : P15L4980S0O0.box = b := Option.some.inj (sourceP15L4980S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0013.rowP15L4980S0O0 p w inside
  · subst k
    have same : P15L4980S2O0.box = b := Option.some.inj (sourceP15L4980S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0013.rowP15L4980S2O0 p w inside
  · subst k
    have same : P15L6148S0O0.box = b := Option.some.inj (sourceP15L6148S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0013.rowP15L6148S0O0 p w inside
  · subst k
    have same : P15L6148S1O0.box = b := Option.some.inj (sourceP15L6148S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0013.rowP15L6148S1O0 p w inside
  · subst k
    have same : P15L6148S2O0.box = b := Option.some.inj (sourceP15L6148S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0013.rowP15L6148S2O0 p w inside
  · subst k
    have same : P15L6148S3O0.box = b := Option.some.inj (sourceP15L6148S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0013.rowP15L6148S3O0 p w inside
  · subst k
    have same : P15L6148S4O0.box = b := Option.some.inj (sourceP15L6148S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0013.rowP15L6148S4O0 p w inside
  · subst k
    have same : P15L6148S5O0.box = b := Option.some.inj (sourceP15L6148S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0013.rowP15L6148S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0015Block0013
