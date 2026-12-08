import Cloud.Route.Crop.AppliedLinksPart0638Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0638Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((638,2873,6,0),P638L2873S6O0.box),((638,2873,7,0),P638L2873S7O0.box),((638,2873,8,0),P638L2873S8O0.box),((638,2901,11,0),P638L2901S11O0.box),((638,2910,0,0),P638L2910S0O0.box),((638,2910,1,0),P638L2910S1O0.box),((638,2910,2,0),P638L2910S2O0.box),((638,2910,3,0),P638L2910S3O0.box),((638,2910,5,0),P638L2910S5O0.box),((638,2910,7,0),P638L2910S7O0.box),((638,2914,0,0),P638L2914S0O0.box),((638,2914,2,0),P638L2914S2O0.box),((638,2914,3,0),P638L2914S3O0.box),((638,2914,4,0),P638L2914S4O0.box),((638,2914,5,0),P638L2914S5O0.box),((638,2914,6,0),P638L2914S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP638L2873S6O0 : source (638,2873,6,0) = some P638L2873S6O0.box := by decide +kernel
theorem sourceP638L2873S7O0 : source (638,2873,7,0) = some P638L2873S7O0.box := by decide +kernel
theorem sourceP638L2873S8O0 : source (638,2873,8,0) = some P638L2873S8O0.box := by decide +kernel
theorem sourceP638L2901S11O0 : source (638,2901,11,0) = some P638L2901S11O0.box := by decide +kernel
theorem sourceP638L2910S0O0 : source (638,2910,0,0) = some P638L2910S0O0.box := by decide +kernel
theorem sourceP638L2910S1O0 : source (638,2910,1,0) = some P638L2910S1O0.box := by decide +kernel
theorem sourceP638L2910S2O0 : source (638,2910,2,0) = some P638L2910S2O0.box := by decide +kernel
theorem sourceP638L2910S3O0 : source (638,2910,3,0) = some P638L2910S3O0.box := by decide +kernel
theorem sourceP638L2910S5O0 : source (638,2910,5,0) = some P638L2910S5O0.box := by decide +kernel
theorem sourceP638L2910S7O0 : source (638,2910,7,0) = some P638L2910S7O0.box := by decide +kernel
theorem sourceP638L2914S0O0 : source (638,2914,0,0) = some P638L2914S0O0.box := by decide +kernel
theorem sourceP638L2914S2O0 : source (638,2914,2,0) = some P638L2914S2O0.box := by decide +kernel
theorem sourceP638L2914S3O0 : source (638,2914,3,0) = some P638L2914S3O0.box := by decide +kernel
theorem sourceP638L2914S4O0 : source (638,2914,4,0) = some P638L2914S4O0.box := by decide +kernel
theorem sourceP638L2914S5O0 : source (638,2914,5,0) = some P638L2914S5O0.box := by decide +kernel
theorem sourceP638L2914S6O0 : source (638,2914,6,0) = some P638L2914S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (638,2873,6,0) ∨ k = (638,2873,7,0) ∨ k = (638,2873,8,0) ∨ k = (638,2901,11,0) ∨ k = (638,2910,0,0) ∨ k = (638,2910,1,0) ∨ k = (638,2910,2,0) ∨ k = (638,2910,3,0) ∨ k = (638,2910,5,0) ∨ k = (638,2910,7,0) ∨ k = (638,2914,0,0) ∨ k = (638,2914,2,0) ∨ k = (638,2914,3,0) ∨ k = (638,2914,4,0) ∨ k = (638,2914,5,0) ∨ k = (638,2914,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0638.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P638L2873S6O0.box = b := Option.some.inj (sourceP638L2873S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0002.rowP638L2873S6O0 p w inside
  · subst k
    have same : P638L2873S7O0.box = b := Option.some.inj (sourceP638L2873S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0002.rowP638L2873S7O0 p w inside
  · subst k
    have same : P638L2873S8O0.box = b := Option.some.inj (sourceP638L2873S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0002.rowP638L2873S8O0 p w inside
  · subst k
    have same : P638L2901S11O0.box = b := Option.some.inj (sourceP638L2901S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0002.rowP638L2901S11O0 p w inside
  · subst k
    have same : P638L2910S0O0.box = b := Option.some.inj (sourceP638L2910S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0002.rowP638L2910S0O0 p w inside
  · subst k
    have same : P638L2910S1O0.box = b := Option.some.inj (sourceP638L2910S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0002.rowP638L2910S1O0 p w inside
  · subst k
    have same : P638L2910S2O0.box = b := Option.some.inj (sourceP638L2910S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0002.rowP638L2910S2O0 p w inside
  · subst k
    have same : P638L2910S3O0.box = b := Option.some.inj (sourceP638L2910S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0002.rowP638L2910S3O0 p w inside
  · subst k
    have same : P638L2910S5O0.box = b := Option.some.inj (sourceP638L2910S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0002.rowP638L2910S5O0 p w inside
  · subst k
    have same : P638L2910S7O0.box = b := Option.some.inj (sourceP638L2910S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0002.rowP638L2910S7O0 p w inside
  · subst k
    have same : P638L2914S0O0.box = b := Option.some.inj (sourceP638L2914S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0002.rowP638L2914S0O0 p w inside
  · subst k
    have same : P638L2914S2O0.box = b := Option.some.inj (sourceP638L2914S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0002.rowP638L2914S2O0 p w inside
  · subst k
    have same : P638L2914S3O0.box = b := Option.some.inj (sourceP638L2914S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0002.rowP638L2914S3O0 p w inside
  · subst k
    have same : P638L2914S4O0.box = b := Option.some.inj (sourceP638L2914S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0002.rowP638L2914S4O0 p w inside
  · subst k
    have same : P638L2914S5O0.box = b := Option.some.inj (sourceP638L2914S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0002.rowP638L2914S5O0 p w inside
  · subst k
    have same : P638L2914S6O0.box = b := Option.some.inj (sourceP638L2914S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0002.rowP638L2914S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0638Block0002
