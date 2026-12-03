import Cloud.Route.Crop.AppliedLinksPart0000Block0038
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0038
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,11708,1,0),P0L11708S1O0.box),((0,11712,0,0),P0L11712S0O0.box),((0,11712,2,0),P0L11712S2O0.box),((0,11712,3,0),P0L11712S3O0.box),((0,11712,4,0),P0L11712S4O0.box),((0,11712,5,0),P0L11712S5O0.box),((0,11713,0,0),P0L11713S0O0.box),((0,11713,2,0),P0L11713S2O0.box),((0,11722,0,0),P0L11722S0O0.box),((0,11722,1,0),P0L11722S1O0.box),((0,11737,2,0),P0L11737S2O0.box),((0,11737,5,0),P0L11737S5O0.box),((0,11737,7,0),P0L11737S7O0.box),((0,11737,9,0),P0L11737S9O0.box),((0,11738,0,0),P0L11738S0O0.box),((0,11738,1,0),P0L11738S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L11708S1O0 : source (0,11708,1,0) = some P0L11708S1O0.box := by decide +kernel
theorem sourceP0L11712S0O0 : source (0,11712,0,0) = some P0L11712S0O0.box := by decide +kernel
theorem sourceP0L11712S2O0 : source (0,11712,2,0) = some P0L11712S2O0.box := by decide +kernel
theorem sourceP0L11712S3O0 : source (0,11712,3,0) = some P0L11712S3O0.box := by decide +kernel
theorem sourceP0L11712S4O0 : source (0,11712,4,0) = some P0L11712S4O0.box := by decide +kernel
theorem sourceP0L11712S5O0 : source (0,11712,5,0) = some P0L11712S5O0.box := by decide +kernel
theorem sourceP0L11713S0O0 : source (0,11713,0,0) = some P0L11713S0O0.box := by decide +kernel
theorem sourceP0L11713S2O0 : source (0,11713,2,0) = some P0L11713S2O0.box := by decide +kernel
theorem sourceP0L11722S0O0 : source (0,11722,0,0) = some P0L11722S0O0.box := by decide +kernel
theorem sourceP0L11722S1O0 : source (0,11722,1,0) = some P0L11722S1O0.box := by decide +kernel
theorem sourceP0L11737S2O0 : source (0,11737,2,0) = some P0L11737S2O0.box := by decide +kernel
theorem sourceP0L11737S5O0 : source (0,11737,5,0) = some P0L11737S5O0.box := by decide +kernel
theorem sourceP0L11737S7O0 : source (0,11737,7,0) = some P0L11737S7O0.box := by decide +kernel
theorem sourceP0L11737S9O0 : source (0,11737,9,0) = some P0L11737S9O0.box := by decide +kernel
theorem sourceP0L11738S0O0 : source (0,11738,0,0) = some P0L11738S0O0.box := by decide +kernel
theorem sourceP0L11738S1O0 : source (0,11738,1,0) = some P0L11738S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,11708,1,0) ∨ k = (0,11712,0,0) ∨ k = (0,11712,2,0) ∨ k = (0,11712,3,0) ∨ k = (0,11712,4,0) ∨ k = (0,11712,5,0) ∨ k = (0,11713,0,0) ∨ k = (0,11713,2,0) ∨ k = (0,11722,0,0) ∨ k = (0,11722,1,0) ∨ k = (0,11737,2,0) ∨ k = (0,11737,5,0) ∨ k = (0,11737,7,0) ∨ k = (0,11737,9,0) ∨ k = (0,11738,0,0) ∨ k = (0,11738,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L11708S1O0.box = b := Option.some.inj (sourceP0L11708S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0038.rowP0L11708S1O0 p w inside
  · subst k
    have same : P0L11712S0O0.box = b := Option.some.inj (sourceP0L11712S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0038.rowP0L11712S0O0 p w inside
  · subst k
    have same : P0L11712S2O0.box = b := Option.some.inj (sourceP0L11712S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0038.rowP0L11712S2O0 p w inside
  · subst k
    have same : P0L11712S3O0.box = b := Option.some.inj (sourceP0L11712S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0038.rowP0L11712S3O0 p w inside
  · subst k
    have same : P0L11712S4O0.box = b := Option.some.inj (sourceP0L11712S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0038.rowP0L11712S4O0 p w inside
  · subst k
    have same : P0L11712S5O0.box = b := Option.some.inj (sourceP0L11712S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0038.rowP0L11712S5O0 p w inside
  · subst k
    have same : P0L11713S0O0.box = b := Option.some.inj (sourceP0L11713S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0038.rowP0L11713S0O0 p w inside
  · subst k
    have same : P0L11713S2O0.box = b := Option.some.inj (sourceP0L11713S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0038.rowP0L11713S2O0 p w inside
  · subst k
    have same : P0L11722S0O0.box = b := Option.some.inj (sourceP0L11722S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0038.rowP0L11722S0O0 p w inside
  · subst k
    have same : P0L11722S1O0.box = b := Option.some.inj (sourceP0L11722S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0038.rowP0L11722S1O0 p w inside
  · subst k
    have same : P0L11737S2O0.box = b := Option.some.inj (sourceP0L11737S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0038.rowP0L11737S2O0 p w inside
  · subst k
    have same : P0L11737S5O0.box = b := Option.some.inj (sourceP0L11737S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0038.rowP0L11737S5O0 p w inside
  · subst k
    have same : P0L11737S7O0.box = b := Option.some.inj (sourceP0L11737S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0038.rowP0L11737S7O0 p w inside
  · subst k
    have same : P0L11737S9O0.box = b := Option.some.inj (sourceP0L11737S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0038.rowP0L11737S9O0 p w inside
  · subst k
    have same : P0L11738S0O0.box = b := Option.some.inj (sourceP0L11738S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0038.rowP0L11738S0O0 p w inside
  · subst k
    have same : P0L11738S1O0.box = b := Option.some.inj (sourceP0L11738S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0038.rowP0L11738S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0038
