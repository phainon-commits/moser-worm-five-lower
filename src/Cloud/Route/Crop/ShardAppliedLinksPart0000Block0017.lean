import Cloud.Route.Crop.AppliedLinksPart0000Block0017
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0017
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,7947,8,0),P0L7947S8O0.box),((0,7947,9,0),P0L7947S9O0.box),((0,8233,0,0),P0L8233S0O0.box),((0,8233,5,0),P0L8233S5O0.box),((0,8233,6,0),P0L8233S6O0.box),((0,8233,7,0),P0L8233S7O0.box),((0,8233,8,0),P0L8233S8O0.box),((0,8524,0,0),P0L8524S0O0.box),((0,8524,1,0),P0L8524S1O0.box),((0,8524,2,0),P0L8524S2O0.box),((0,8524,3,0),P0L8524S3O0.box),((0,8524,4,0),P0L8524S4O0.box),((0,8524,7,0),P0L8524S7O0.box),((0,8524,8,0),P0L8524S8O0.box),((0,8524,9,0),P0L8524S9O0.box),((0,8524,10,0),P0L8524S10O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L7947S8O0 : source (0,7947,8,0) = some P0L7947S8O0.box := by decide +kernel
theorem sourceP0L7947S9O0 : source (0,7947,9,0) = some P0L7947S9O0.box := by decide +kernel
theorem sourceP0L8233S0O0 : source (0,8233,0,0) = some P0L8233S0O0.box := by decide +kernel
theorem sourceP0L8233S5O0 : source (0,8233,5,0) = some P0L8233S5O0.box := by decide +kernel
theorem sourceP0L8233S6O0 : source (0,8233,6,0) = some P0L8233S6O0.box := by decide +kernel
theorem sourceP0L8233S7O0 : source (0,8233,7,0) = some P0L8233S7O0.box := by decide +kernel
theorem sourceP0L8233S8O0 : source (0,8233,8,0) = some P0L8233S8O0.box := by decide +kernel
theorem sourceP0L8524S0O0 : source (0,8524,0,0) = some P0L8524S0O0.box := by decide +kernel
theorem sourceP0L8524S1O0 : source (0,8524,1,0) = some P0L8524S1O0.box := by decide +kernel
theorem sourceP0L8524S2O0 : source (0,8524,2,0) = some P0L8524S2O0.box := by decide +kernel
theorem sourceP0L8524S3O0 : source (0,8524,3,0) = some P0L8524S3O0.box := by decide +kernel
theorem sourceP0L8524S4O0 : source (0,8524,4,0) = some P0L8524S4O0.box := by decide +kernel
theorem sourceP0L8524S7O0 : source (0,8524,7,0) = some P0L8524S7O0.box := by decide +kernel
theorem sourceP0L8524S8O0 : source (0,8524,8,0) = some P0L8524S8O0.box := by decide +kernel
theorem sourceP0L8524S9O0 : source (0,8524,9,0) = some P0L8524S9O0.box := by decide +kernel
theorem sourceP0L8524S10O0 : source (0,8524,10,0) = some P0L8524S10O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,7947,8,0) ∨ k = (0,7947,9,0) ∨ k = (0,8233,0,0) ∨ k = (0,8233,5,0) ∨ k = (0,8233,6,0) ∨ k = (0,8233,7,0) ∨ k = (0,8233,8,0) ∨ k = (0,8524,0,0) ∨ k = (0,8524,1,0) ∨ k = (0,8524,2,0) ∨ k = (0,8524,3,0) ∨ k = (0,8524,4,0) ∨ k = (0,8524,7,0) ∨ k = (0,8524,8,0) ∨ k = (0,8524,9,0) ∨ k = (0,8524,10,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L7947S8O0.box = b := Option.some.inj (sourceP0L7947S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0017.rowP0L7947S8O0 p w inside
  · subst k
    have same : P0L7947S9O0.box = b := Option.some.inj (sourceP0L7947S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0017.rowP0L7947S9O0 p w inside
  · subst k
    have same : P0L8233S0O0.box = b := Option.some.inj (sourceP0L8233S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0017.rowP0L8233S0O0 p w inside
  · subst k
    have same : P0L8233S5O0.box = b := Option.some.inj (sourceP0L8233S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0017.rowP0L8233S5O0 p w inside
  · subst k
    have same : P0L8233S6O0.box = b := Option.some.inj (sourceP0L8233S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0017.rowP0L8233S6O0 p w inside
  · subst k
    have same : P0L8233S7O0.box = b := Option.some.inj (sourceP0L8233S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0017.rowP0L8233S7O0 p w inside
  · subst k
    have same : P0L8233S8O0.box = b := Option.some.inj (sourceP0L8233S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0017.rowP0L8233S8O0 p w inside
  · subst k
    have same : P0L8524S0O0.box = b := Option.some.inj (sourceP0L8524S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0017.rowP0L8524S0O0 p w inside
  · subst k
    have same : P0L8524S1O0.box = b := Option.some.inj (sourceP0L8524S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0017.rowP0L8524S1O0 p w inside
  · subst k
    have same : P0L8524S2O0.box = b := Option.some.inj (sourceP0L8524S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0017.rowP0L8524S2O0 p w inside
  · subst k
    have same : P0L8524S3O0.box = b := Option.some.inj (sourceP0L8524S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0017.rowP0L8524S3O0 p w inside
  · subst k
    have same : P0L8524S4O0.box = b := Option.some.inj (sourceP0L8524S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0017.rowP0L8524S4O0 p w inside
  · subst k
    have same : P0L8524S7O0.box = b := Option.some.inj (sourceP0L8524S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0017.rowP0L8524S7O0 p w inside
  · subst k
    have same : P0L8524S8O0.box = b := Option.some.inj (sourceP0L8524S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0017.rowP0L8524S8O0 p w inside
  · subst k
    have same : P0L8524S9O0.box = b := Option.some.inj (sourceP0L8524S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0017.rowP0L8524S9O0 p w inside
  · subst k
    have same : P0L8524S10O0.box = b := Option.some.inj (sourceP0L8524S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0017.rowP0L8524S10O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0017
