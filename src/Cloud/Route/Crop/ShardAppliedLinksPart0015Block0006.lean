import Cloud.Route.Crop.AppliedLinksPart0015Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0015Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((15,3769,0,0),P15L3769S0O0.box),((15,3769,1,0),P15L3769S1O0.box),((15,3769,2,0),P15L3769S2O0.box),((15,3769,3,0),P15L3769S3O0.box),((15,3769,11,0),P15L3769S11O0.box),((15,3769,12,0),P15L3769S12O0.box),((15,3844,0,0),P15L3844S0O0.box),((15,3954,0,0),P15L3954S0O0.box),((15,3954,1,0),P15L3954S1O0.box),((15,3954,2,0),P15L3954S2O0.box),((15,3954,3,0),P15L3954S3O0.box),((15,3954,4,0),P15L3954S4O0.box),((15,3954,5,0),P15L3954S5O0.box),((15,3954,6,0),P15L3954S6O0.box),((15,3954,7,0),P15L3954S7O0.box),((15,3954,8,0),P15L3954S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP15L3769S0O0 : source (15,3769,0,0) = some P15L3769S0O0.box := by decide +kernel
theorem sourceP15L3769S1O0 : source (15,3769,1,0) = some P15L3769S1O0.box := by decide +kernel
theorem sourceP15L3769S2O0 : source (15,3769,2,0) = some P15L3769S2O0.box := by decide +kernel
theorem sourceP15L3769S3O0 : source (15,3769,3,0) = some P15L3769S3O0.box := by decide +kernel
theorem sourceP15L3769S11O0 : source (15,3769,11,0) = some P15L3769S11O0.box := by decide +kernel
theorem sourceP15L3769S12O0 : source (15,3769,12,0) = some P15L3769S12O0.box := by decide +kernel
theorem sourceP15L3844S0O0 : source (15,3844,0,0) = some P15L3844S0O0.box := by decide +kernel
theorem sourceP15L3954S0O0 : source (15,3954,0,0) = some P15L3954S0O0.box := by decide +kernel
theorem sourceP15L3954S1O0 : source (15,3954,1,0) = some P15L3954S1O0.box := by decide +kernel
theorem sourceP15L3954S2O0 : source (15,3954,2,0) = some P15L3954S2O0.box := by decide +kernel
theorem sourceP15L3954S3O0 : source (15,3954,3,0) = some P15L3954S3O0.box := by decide +kernel
theorem sourceP15L3954S4O0 : source (15,3954,4,0) = some P15L3954S4O0.box := by decide +kernel
theorem sourceP15L3954S5O0 : source (15,3954,5,0) = some P15L3954S5O0.box := by decide +kernel
theorem sourceP15L3954S6O0 : source (15,3954,6,0) = some P15L3954S6O0.box := by decide +kernel
theorem sourceP15L3954S7O0 : source (15,3954,7,0) = some P15L3954S7O0.box := by decide +kernel
theorem sourceP15L3954S8O0 : source (15,3954,8,0) = some P15L3954S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (15,3769,0,0) ∨ k = (15,3769,1,0) ∨ k = (15,3769,2,0) ∨ k = (15,3769,3,0) ∨ k = (15,3769,11,0) ∨ k = (15,3769,12,0) ∨ k = (15,3844,0,0) ∨ k = (15,3954,0,0) ∨ k = (15,3954,1,0) ∨ k = (15,3954,2,0) ∨ k = (15,3954,3,0) ∨ k = (15,3954,4,0) ∨ k = (15,3954,5,0) ∨ k = (15,3954,6,0) ∨ k = (15,3954,7,0) ∨ k = (15,3954,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0015.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P15L3769S0O0.box = b := Option.some.inj (sourceP15L3769S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0006.rowP15L3769S0O0 p w inside
  · subst k
    have same : P15L3769S1O0.box = b := Option.some.inj (sourceP15L3769S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0006.rowP15L3769S1O0 p w inside
  · subst k
    have same : P15L3769S2O0.box = b := Option.some.inj (sourceP15L3769S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0006.rowP15L3769S2O0 p w inside
  · subst k
    have same : P15L3769S3O0.box = b := Option.some.inj (sourceP15L3769S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0006.rowP15L3769S3O0 p w inside
  · subst k
    have same : P15L3769S11O0.box = b := Option.some.inj (sourceP15L3769S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0006.rowP15L3769S11O0 p w inside
  · subst k
    have same : P15L3769S12O0.box = b := Option.some.inj (sourceP15L3769S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0006.rowP15L3769S12O0 p w inside
  · subst k
    have same : P15L3844S0O0.box = b := Option.some.inj (sourceP15L3844S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0006.rowP15L3844S0O0 p w inside
  · subst k
    have same : P15L3954S0O0.box = b := Option.some.inj (sourceP15L3954S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0006.rowP15L3954S0O0 p w inside
  · subst k
    have same : P15L3954S1O0.box = b := Option.some.inj (sourceP15L3954S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0006.rowP15L3954S1O0 p w inside
  · subst k
    have same : P15L3954S2O0.box = b := Option.some.inj (sourceP15L3954S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0006.rowP15L3954S2O0 p w inside
  · subst k
    have same : P15L3954S3O0.box = b := Option.some.inj (sourceP15L3954S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0006.rowP15L3954S3O0 p w inside
  · subst k
    have same : P15L3954S4O0.box = b := Option.some.inj (sourceP15L3954S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0006.rowP15L3954S4O0 p w inside
  · subst k
    have same : P15L3954S5O0.box = b := Option.some.inj (sourceP15L3954S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0006.rowP15L3954S5O0 p w inside
  · subst k
    have same : P15L3954S6O0.box = b := Option.some.inj (sourceP15L3954S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0006.rowP15L3954S6O0 p w inside
  · subst k
    have same : P15L3954S7O0.box = b := Option.some.inj (sourceP15L3954S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0006.rowP15L3954S7O0 p w inside
  · subst k
    have same : P15L3954S8O0.box = b := Option.some.inj (sourceP15L3954S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0006.rowP15L3954S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0015Block0006
