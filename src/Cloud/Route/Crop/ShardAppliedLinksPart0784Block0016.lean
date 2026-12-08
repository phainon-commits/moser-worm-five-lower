import Cloud.Route.Crop.AppliedLinksPart0784Block0016
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0016
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,11380,1,0),P784L11380S1O0.box),((784,11380,2,0),P784L11380S2O0.box),((784,11380,7,0),P784L11380S7O0.box),((784,11381,0,0),P784L11381S0O0.box),((784,11381,1,0),P784L11381S1O0.box),((784,11381,2,0),P784L11381S2O0.box),((784,11392,0,0),P784L11392S0O0.box),((784,11393,1,0),P784L11393S1O0.box),((784,11396,0,0),P784L11396S0O0.box),((784,11415,0,0),P784L11415S0O0.box),((784,11422,0,0),P784L11422S0O0.box),((784,11422,1,0),P784L11422S1O0.box),((784,11423,1,0),P784L11423S1O0.box),((784,11423,4,0),P784L11423S4O0.box),((784,11423,5,0),P784L11423S5O0.box),((784,11431,4,0),P784L11431S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L11380S1O0 : source (784,11380,1,0) = some P784L11380S1O0.box := by decide +kernel
theorem sourceP784L11380S2O0 : source (784,11380,2,0) = some P784L11380S2O0.box := by decide +kernel
theorem sourceP784L11380S7O0 : source (784,11380,7,0) = some P784L11380S7O0.box := by decide +kernel
theorem sourceP784L11381S0O0 : source (784,11381,0,0) = some P784L11381S0O0.box := by decide +kernel
theorem sourceP784L11381S1O0 : source (784,11381,1,0) = some P784L11381S1O0.box := by decide +kernel
theorem sourceP784L11381S2O0 : source (784,11381,2,0) = some P784L11381S2O0.box := by decide +kernel
theorem sourceP784L11392S0O0 : source (784,11392,0,0) = some P784L11392S0O0.box := by decide +kernel
theorem sourceP784L11393S1O0 : source (784,11393,1,0) = some P784L11393S1O0.box := by decide +kernel
theorem sourceP784L11396S0O0 : source (784,11396,0,0) = some P784L11396S0O0.box := by decide +kernel
theorem sourceP784L11415S0O0 : source (784,11415,0,0) = some P784L11415S0O0.box := by decide +kernel
theorem sourceP784L11422S0O0 : source (784,11422,0,0) = some P784L11422S0O0.box := by decide +kernel
theorem sourceP784L11422S1O0 : source (784,11422,1,0) = some P784L11422S1O0.box := by decide +kernel
theorem sourceP784L11423S1O0 : source (784,11423,1,0) = some P784L11423S1O0.box := by decide +kernel
theorem sourceP784L11423S4O0 : source (784,11423,4,0) = some P784L11423S4O0.box := by decide +kernel
theorem sourceP784L11423S5O0 : source (784,11423,5,0) = some P784L11423S5O0.box := by decide +kernel
theorem sourceP784L11431S4O0 : source (784,11431,4,0) = some P784L11431S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,11380,1,0) ∨ k = (784,11380,2,0) ∨ k = (784,11380,7,0) ∨ k = (784,11381,0,0) ∨ k = (784,11381,1,0) ∨ k = (784,11381,2,0) ∨ k = (784,11392,0,0) ∨ k = (784,11393,1,0) ∨ k = (784,11396,0,0) ∨ k = (784,11415,0,0) ∨ k = (784,11422,0,0) ∨ k = (784,11422,1,0) ∨ k = (784,11423,1,0) ∨ k = (784,11423,4,0) ∨ k = (784,11423,5,0) ∨ k = (784,11431,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P784L11380S1O0.box = b := Option.some.inj (sourceP784L11380S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0016.rowP784L11380S1O0 p w inside
  · subst k
    have same : P784L11380S2O0.box = b := Option.some.inj (sourceP784L11380S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0016.rowP784L11380S2O0 p w inside
  · subst k
    have same : P784L11380S7O0.box = b := Option.some.inj (sourceP784L11380S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0016.rowP784L11380S7O0 p w inside
  · subst k
    have same : P784L11381S0O0.box = b := Option.some.inj (sourceP784L11381S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0016.rowP784L11381S0O0 p w inside
  · subst k
    have same : P784L11381S1O0.box = b := Option.some.inj (sourceP784L11381S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0016.rowP784L11381S1O0 p w inside
  · subst k
    have same : P784L11381S2O0.box = b := Option.some.inj (sourceP784L11381S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0016.rowP784L11381S2O0 p w inside
  · subst k
    have same : P784L11392S0O0.box = b := Option.some.inj (sourceP784L11392S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0016.rowP784L11392S0O0 p w inside
  · subst k
    have same : P784L11393S1O0.box = b := Option.some.inj (sourceP784L11393S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0016.rowP784L11393S1O0 p w inside
  · subst k
    have same : P784L11396S0O0.box = b := Option.some.inj (sourceP784L11396S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0016.rowP784L11396S0O0 p w inside
  · subst k
    have same : P784L11415S0O0.box = b := Option.some.inj (sourceP784L11415S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0016.rowP784L11415S0O0 p w inside
  · subst k
    have same : P784L11422S0O0.box = b := Option.some.inj (sourceP784L11422S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0016.rowP784L11422S0O0 p w inside
  · subst k
    have same : P784L11422S1O0.box = b := Option.some.inj (sourceP784L11422S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0016.rowP784L11422S1O0 p w inside
  · subst k
    have same : P784L11423S1O0.box = b := Option.some.inj (sourceP784L11423S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0016.rowP784L11423S1O0 p w inside
  · subst k
    have same : P784L11423S4O0.box = b := Option.some.inj (sourceP784L11423S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0016.rowP784L11423S4O0 p w inside
  · subst k
    have same : P784L11423S5O0.box = b := Option.some.inj (sourceP784L11423S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0016.rowP784L11423S5O0 p w inside
  · subst k
    have same : P784L11431S4O0.box = b := Option.some.inj (sourceP784L11431S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0016.rowP784L11431S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0016
