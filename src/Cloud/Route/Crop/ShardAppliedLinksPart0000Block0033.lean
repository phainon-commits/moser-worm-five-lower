import Cloud.Route.Crop.AppliedLinksPart0000Block0033
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0033
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,11236,0,0),P0L11236S0O0.box),((0,11236,6,0),P0L11236S6O0.box),((0,11236,7,0),P0L11236S7O0.box),((0,11236,8,0),P0L11236S8O0.box),((0,11271,0,0),P0L11271S0O0.box),((0,11271,1,0),P0L11271S1O0.box),((0,11271,2,0),P0L11271S2O0.box),((0,11271,3,0),P0L11271S3O0.box),((0,11271,4,0),P0L11271S4O0.box),((0,11271,5,0),P0L11271S5O0.box),((0,11276,1,0),P0L11276S1O0.box),((0,11276,2,0),P0L11276S2O0.box),((0,11276,3,0),P0L11276S3O0.box),((0,11276,4,0),P0L11276S4O0.box),((0,11276,5,0),P0L11276S5O0.box),((0,11276,6,0),P0L11276S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L11236S0O0 : source (0,11236,0,0) = some P0L11236S0O0.box := by decide +kernel
theorem sourceP0L11236S6O0 : source (0,11236,6,0) = some P0L11236S6O0.box := by decide +kernel
theorem sourceP0L11236S7O0 : source (0,11236,7,0) = some P0L11236S7O0.box := by decide +kernel
theorem sourceP0L11236S8O0 : source (0,11236,8,0) = some P0L11236S8O0.box := by decide +kernel
theorem sourceP0L11271S0O0 : source (0,11271,0,0) = some P0L11271S0O0.box := by decide +kernel
theorem sourceP0L11271S1O0 : source (0,11271,1,0) = some P0L11271S1O0.box := by decide +kernel
theorem sourceP0L11271S2O0 : source (0,11271,2,0) = some P0L11271S2O0.box := by decide +kernel
theorem sourceP0L11271S3O0 : source (0,11271,3,0) = some P0L11271S3O0.box := by decide +kernel
theorem sourceP0L11271S4O0 : source (0,11271,4,0) = some P0L11271S4O0.box := by decide +kernel
theorem sourceP0L11271S5O0 : source (0,11271,5,0) = some P0L11271S5O0.box := by decide +kernel
theorem sourceP0L11276S1O0 : source (0,11276,1,0) = some P0L11276S1O0.box := by decide +kernel
theorem sourceP0L11276S2O0 : source (0,11276,2,0) = some P0L11276S2O0.box := by decide +kernel
theorem sourceP0L11276S3O0 : source (0,11276,3,0) = some P0L11276S3O0.box := by decide +kernel
theorem sourceP0L11276S4O0 : source (0,11276,4,0) = some P0L11276S4O0.box := by decide +kernel
theorem sourceP0L11276S5O0 : source (0,11276,5,0) = some P0L11276S5O0.box := by decide +kernel
theorem sourceP0L11276S6O0 : source (0,11276,6,0) = some P0L11276S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,11236,0,0) ∨ k = (0,11236,6,0) ∨ k = (0,11236,7,0) ∨ k = (0,11236,8,0) ∨ k = (0,11271,0,0) ∨ k = (0,11271,1,0) ∨ k = (0,11271,2,0) ∨ k = (0,11271,3,0) ∨ k = (0,11271,4,0) ∨ k = (0,11271,5,0) ∨ k = (0,11276,1,0) ∨ k = (0,11276,2,0) ∨ k = (0,11276,3,0) ∨ k = (0,11276,4,0) ∨ k = (0,11276,5,0) ∨ k = (0,11276,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L11236S0O0.box = b := Option.some.inj (sourceP0L11236S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0033.rowP0L11236S0O0 p w inside
  · subst k
    have same : P0L11236S6O0.box = b := Option.some.inj (sourceP0L11236S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0033.rowP0L11236S6O0 p w inside
  · subst k
    have same : P0L11236S7O0.box = b := Option.some.inj (sourceP0L11236S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0033.rowP0L11236S7O0 p w inside
  · subst k
    have same : P0L11236S8O0.box = b := Option.some.inj (sourceP0L11236S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0033.rowP0L11236S8O0 p w inside
  · subst k
    have same : P0L11271S0O0.box = b := Option.some.inj (sourceP0L11271S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0033.rowP0L11271S0O0 p w inside
  · subst k
    have same : P0L11271S1O0.box = b := Option.some.inj (sourceP0L11271S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0033.rowP0L11271S1O0 p w inside
  · subst k
    have same : P0L11271S2O0.box = b := Option.some.inj (sourceP0L11271S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0033.rowP0L11271S2O0 p w inside
  · subst k
    have same : P0L11271S3O0.box = b := Option.some.inj (sourceP0L11271S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0033.rowP0L11271S3O0 p w inside
  · subst k
    have same : P0L11271S4O0.box = b := Option.some.inj (sourceP0L11271S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0033.rowP0L11271S4O0 p w inside
  · subst k
    have same : P0L11271S5O0.box = b := Option.some.inj (sourceP0L11271S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0033.rowP0L11271S5O0 p w inside
  · subst k
    have same : P0L11276S1O0.box = b := Option.some.inj (sourceP0L11276S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0033.rowP0L11276S1O0 p w inside
  · subst k
    have same : P0L11276S2O0.box = b := Option.some.inj (sourceP0L11276S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0033.rowP0L11276S2O0 p w inside
  · subst k
    have same : P0L11276S3O0.box = b := Option.some.inj (sourceP0L11276S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0033.rowP0L11276S3O0 p w inside
  · subst k
    have same : P0L11276S4O0.box = b := Option.some.inj (sourceP0L11276S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0033.rowP0L11276S4O0 p w inside
  · subst k
    have same : P0L11276S5O0.box = b := Option.some.inj (sourceP0L11276S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0033.rowP0L11276S5O0 p w inside
  · subst k
    have same : P0L11276S6O0.box = b := Option.some.inj (sourceP0L11276S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0033.rowP0L11276S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0033
