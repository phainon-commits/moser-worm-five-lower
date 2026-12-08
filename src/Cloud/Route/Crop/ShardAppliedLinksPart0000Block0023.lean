import Cloud.Route.Crop.AppliedLinksPart0000Block0023
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0023
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,9366,0,0),P0L9366S0O0.box),((0,9366,1,0),P0L9366S1O0.box),((0,9371,1,0),P0L9371S1O0.box),((0,9371,3,0),P0L9371S3O0.box),((0,9371,4,0),P0L9371S4O0.box),((0,9371,5,0),P0L9371S5O0.box),((0,9372,0,0),P0L9372S0O0.box),((0,9391,0,0),P0L9391S0O0.box),((0,9435,0,0),P0L9435S0O0.box),((0,9435,2,0),P0L9435S2O0.box),((0,9479,0,0),P0L9479S0O0.box),((0,9479,2,0),P0L9479S2O0.box),((0,9479,4,0),P0L9479S4O0.box),((0,9544,4,0),P0L9544S4O0.box),((0,9544,6,0),P0L9544S6O0.box),((0,9571,0,0),P0L9571S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L9366S0O0 : source (0,9366,0,0) = some P0L9366S0O0.box := by decide +kernel
theorem sourceP0L9366S1O0 : source (0,9366,1,0) = some P0L9366S1O0.box := by decide +kernel
theorem sourceP0L9371S1O0 : source (0,9371,1,0) = some P0L9371S1O0.box := by decide +kernel
theorem sourceP0L9371S3O0 : source (0,9371,3,0) = some P0L9371S3O0.box := by decide +kernel
theorem sourceP0L9371S4O0 : source (0,9371,4,0) = some P0L9371S4O0.box := by decide +kernel
theorem sourceP0L9371S5O0 : source (0,9371,5,0) = some P0L9371S5O0.box := by decide +kernel
theorem sourceP0L9372S0O0 : source (0,9372,0,0) = some P0L9372S0O0.box := by decide +kernel
theorem sourceP0L9391S0O0 : source (0,9391,0,0) = some P0L9391S0O0.box := by decide +kernel
theorem sourceP0L9435S0O0 : source (0,9435,0,0) = some P0L9435S0O0.box := by decide +kernel
theorem sourceP0L9435S2O0 : source (0,9435,2,0) = some P0L9435S2O0.box := by decide +kernel
theorem sourceP0L9479S0O0 : source (0,9479,0,0) = some P0L9479S0O0.box := by decide +kernel
theorem sourceP0L9479S2O0 : source (0,9479,2,0) = some P0L9479S2O0.box := by decide +kernel
theorem sourceP0L9479S4O0 : source (0,9479,4,0) = some P0L9479S4O0.box := by decide +kernel
theorem sourceP0L9544S4O0 : source (0,9544,4,0) = some P0L9544S4O0.box := by decide +kernel
theorem sourceP0L9544S6O0 : source (0,9544,6,0) = some P0L9544S6O0.box := by decide +kernel
theorem sourceP0L9571S0O0 : source (0,9571,0,0) = some P0L9571S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,9366,0,0) ∨ k = (0,9366,1,0) ∨ k = (0,9371,1,0) ∨ k = (0,9371,3,0) ∨ k = (0,9371,4,0) ∨ k = (0,9371,5,0) ∨ k = (0,9372,0,0) ∨ k = (0,9391,0,0) ∨ k = (0,9435,0,0) ∨ k = (0,9435,2,0) ∨ k = (0,9479,0,0) ∨ k = (0,9479,2,0) ∨ k = (0,9479,4,0) ∨ k = (0,9544,4,0) ∨ k = (0,9544,6,0) ∨ k = (0,9571,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L9366S0O0.box = b := Option.some.inj (sourceP0L9366S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0023.rowP0L9366S0O0 p w inside
  · subst k
    have same : P0L9366S1O0.box = b := Option.some.inj (sourceP0L9366S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0023.rowP0L9366S1O0 p w inside
  · subst k
    have same : P0L9371S1O0.box = b := Option.some.inj (sourceP0L9371S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0023.rowP0L9371S1O0 p w inside
  · subst k
    have same : P0L9371S3O0.box = b := Option.some.inj (sourceP0L9371S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0023.rowP0L9371S3O0 p w inside
  · subst k
    have same : P0L9371S4O0.box = b := Option.some.inj (sourceP0L9371S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0023.rowP0L9371S4O0 p w inside
  · subst k
    have same : P0L9371S5O0.box = b := Option.some.inj (sourceP0L9371S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0023.rowP0L9371S5O0 p w inside
  · subst k
    have same : P0L9372S0O0.box = b := Option.some.inj (sourceP0L9372S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0023.rowP0L9372S0O0 p w inside
  · subst k
    have same : P0L9391S0O0.box = b := Option.some.inj (sourceP0L9391S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0023.rowP0L9391S0O0 p w inside
  · subst k
    have same : P0L9435S0O0.box = b := Option.some.inj (sourceP0L9435S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0023.rowP0L9435S0O0 p w inside
  · subst k
    have same : P0L9435S2O0.box = b := Option.some.inj (sourceP0L9435S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0023.rowP0L9435S2O0 p w inside
  · subst k
    have same : P0L9479S0O0.box = b := Option.some.inj (sourceP0L9479S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0023.rowP0L9479S0O0 p w inside
  · subst k
    have same : P0L9479S2O0.box = b := Option.some.inj (sourceP0L9479S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0023.rowP0L9479S2O0 p w inside
  · subst k
    have same : P0L9479S4O0.box = b := Option.some.inj (sourceP0L9479S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0023.rowP0L9479S4O0 p w inside
  · subst k
    have same : P0L9544S4O0.box = b := Option.some.inj (sourceP0L9544S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0023.rowP0L9544S4O0 p w inside
  · subst k
    have same : P0L9544S6O0.box = b := Option.some.inj (sourceP0L9544S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0023.rowP0L9544S6O0 p w inside
  · subst k
    have same : P0L9571S0O0.box = b := Option.some.inj (sourceP0L9571S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0023.rowP0L9571S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0023
