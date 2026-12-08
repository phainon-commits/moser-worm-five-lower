import Cloud.Route.Crop.AppliedLinksPart0000Block0035
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0035
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,11469,0,0),P0L11469S0O0.box),((0,11469,1,0),P0L11469S1O0.box),((0,11469,2,0),P0L11469S2O0.box),((0,11469,3,0),P0L11469S3O0.box),((0,11469,4,0),P0L11469S4O0.box),((0,11469,5,0),P0L11469S5O0.box),((0,11469,6,0),P0L11469S6O0.box),((0,11614,0,0),P0L11614S0O0.box),((0,11614,1,0),P0L11614S1O0.box),((0,11614,2,0),P0L11614S2O0.box),((0,11614,3,0),P0L11614S3O0.box),((0,11614,4,0),P0L11614S4O0.box),((0,11614,5,0),P0L11614S5O0.box),((0,11614,6,0),P0L11614S6O0.box),((0,11614,7,0),P0L11614S7O0.box),((0,11616,0,0),P0L11616S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L11469S0O0 : source (0,11469,0,0) = some P0L11469S0O0.box := by decide +kernel
theorem sourceP0L11469S1O0 : source (0,11469,1,0) = some P0L11469S1O0.box := by decide +kernel
theorem sourceP0L11469S2O0 : source (0,11469,2,0) = some P0L11469S2O0.box := by decide +kernel
theorem sourceP0L11469S3O0 : source (0,11469,3,0) = some P0L11469S3O0.box := by decide +kernel
theorem sourceP0L11469S4O0 : source (0,11469,4,0) = some P0L11469S4O0.box := by decide +kernel
theorem sourceP0L11469S5O0 : source (0,11469,5,0) = some P0L11469S5O0.box := by decide +kernel
theorem sourceP0L11469S6O0 : source (0,11469,6,0) = some P0L11469S6O0.box := by decide +kernel
theorem sourceP0L11614S0O0 : source (0,11614,0,0) = some P0L11614S0O0.box := by decide +kernel
theorem sourceP0L11614S1O0 : source (0,11614,1,0) = some P0L11614S1O0.box := by decide +kernel
theorem sourceP0L11614S2O0 : source (0,11614,2,0) = some P0L11614S2O0.box := by decide +kernel
theorem sourceP0L11614S3O0 : source (0,11614,3,0) = some P0L11614S3O0.box := by decide +kernel
theorem sourceP0L11614S4O0 : source (0,11614,4,0) = some P0L11614S4O0.box := by decide +kernel
theorem sourceP0L11614S5O0 : source (0,11614,5,0) = some P0L11614S5O0.box := by decide +kernel
theorem sourceP0L11614S6O0 : source (0,11614,6,0) = some P0L11614S6O0.box := by decide +kernel
theorem sourceP0L11614S7O0 : source (0,11614,7,0) = some P0L11614S7O0.box := by decide +kernel
theorem sourceP0L11616S0O0 : source (0,11616,0,0) = some P0L11616S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,11469,0,0) ∨ k = (0,11469,1,0) ∨ k = (0,11469,2,0) ∨ k = (0,11469,3,0) ∨ k = (0,11469,4,0) ∨ k = (0,11469,5,0) ∨ k = (0,11469,6,0) ∨ k = (0,11614,0,0) ∨ k = (0,11614,1,0) ∨ k = (0,11614,2,0) ∨ k = (0,11614,3,0) ∨ k = (0,11614,4,0) ∨ k = (0,11614,5,0) ∨ k = (0,11614,6,0) ∨ k = (0,11614,7,0) ∨ k = (0,11616,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L11469S0O0.box = b := Option.some.inj (sourceP0L11469S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0035.rowP0L11469S0O0 p w inside
  · subst k
    have same : P0L11469S1O0.box = b := Option.some.inj (sourceP0L11469S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0035.rowP0L11469S1O0 p w inside
  · subst k
    have same : P0L11469S2O0.box = b := Option.some.inj (sourceP0L11469S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0035.rowP0L11469S2O0 p w inside
  · subst k
    have same : P0L11469S3O0.box = b := Option.some.inj (sourceP0L11469S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0035.rowP0L11469S3O0 p w inside
  · subst k
    have same : P0L11469S4O0.box = b := Option.some.inj (sourceP0L11469S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0035.rowP0L11469S4O0 p w inside
  · subst k
    have same : P0L11469S5O0.box = b := Option.some.inj (sourceP0L11469S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0035.rowP0L11469S5O0 p w inside
  · subst k
    have same : P0L11469S6O0.box = b := Option.some.inj (sourceP0L11469S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0035.rowP0L11469S6O0 p w inside
  · subst k
    have same : P0L11614S0O0.box = b := Option.some.inj (sourceP0L11614S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0035.rowP0L11614S0O0 p w inside
  · subst k
    have same : P0L11614S1O0.box = b := Option.some.inj (sourceP0L11614S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0035.rowP0L11614S1O0 p w inside
  · subst k
    have same : P0L11614S2O0.box = b := Option.some.inj (sourceP0L11614S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0035.rowP0L11614S2O0 p w inside
  · subst k
    have same : P0L11614S3O0.box = b := Option.some.inj (sourceP0L11614S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0035.rowP0L11614S3O0 p w inside
  · subst k
    have same : P0L11614S4O0.box = b := Option.some.inj (sourceP0L11614S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0035.rowP0L11614S4O0 p w inside
  · subst k
    have same : P0L11614S5O0.box = b := Option.some.inj (sourceP0L11614S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0035.rowP0L11614S5O0 p w inside
  · subst k
    have same : P0L11614S6O0.box = b := Option.some.inj (sourceP0L11614S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0035.rowP0L11614S6O0 p w inside
  · subst k
    have same : P0L11614S7O0.box = b := Option.some.inj (sourceP0L11614S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0035.rowP0L11614S7O0 p w inside
  · subst k
    have same : P0L11616S0O0.box = b := Option.some.inj (sourceP0L11616S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0035.rowP0L11616S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0035
