import Cloud.Route.Crop.AppliedLinksPart0000Block0028
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0028
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,10093,7,0),P0L10093S7O0.box),((0,10093,8,0),P0L10093S8O0.box),((0,10093,9,0),P0L10093S9O0.box),((0,10093,12,0),P0L10093S12O0.box),((0,10094,0,0),P0L10094S0O0.box),((0,10094,4,0),P0L10094S4O0.box),((0,10104,0,0),P0L10104S0O0.box),((0,10111,0,0),P0L10111S0O0.box),((0,10111,1,0),P0L10111S1O0.box),((0,10111,2,0),P0L10111S2O0.box),((0,10127,0,0),P0L10127S0O0.box),((0,10127,1,0),P0L10127S1O0.box),((0,10133,0,0),P0L10133S0O0.box),((0,10133,3,0),P0L10133S3O0.box),((0,10133,5,0),P0L10133S5O0.box),((0,10140,0,0),P0L10140S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L10093S7O0 : source (0,10093,7,0) = some P0L10093S7O0.box := by decide +kernel
theorem sourceP0L10093S8O0 : source (0,10093,8,0) = some P0L10093S8O0.box := by decide +kernel
theorem sourceP0L10093S9O0 : source (0,10093,9,0) = some P0L10093S9O0.box := by decide +kernel
theorem sourceP0L10093S12O0 : source (0,10093,12,0) = some P0L10093S12O0.box := by decide +kernel
theorem sourceP0L10094S0O0 : source (0,10094,0,0) = some P0L10094S0O0.box := by decide +kernel
theorem sourceP0L10094S4O0 : source (0,10094,4,0) = some P0L10094S4O0.box := by decide +kernel
theorem sourceP0L10104S0O0 : source (0,10104,0,0) = some P0L10104S0O0.box := by decide +kernel
theorem sourceP0L10111S0O0 : source (0,10111,0,0) = some P0L10111S0O0.box := by decide +kernel
theorem sourceP0L10111S1O0 : source (0,10111,1,0) = some P0L10111S1O0.box := by decide +kernel
theorem sourceP0L10111S2O0 : source (0,10111,2,0) = some P0L10111S2O0.box := by decide +kernel
theorem sourceP0L10127S0O0 : source (0,10127,0,0) = some P0L10127S0O0.box := by decide +kernel
theorem sourceP0L10127S1O0 : source (0,10127,1,0) = some P0L10127S1O0.box := by decide +kernel
theorem sourceP0L10133S0O0 : source (0,10133,0,0) = some P0L10133S0O0.box := by decide +kernel
theorem sourceP0L10133S3O0 : source (0,10133,3,0) = some P0L10133S3O0.box := by decide +kernel
theorem sourceP0L10133S5O0 : source (0,10133,5,0) = some P0L10133S5O0.box := by decide +kernel
theorem sourceP0L10140S0O0 : source (0,10140,0,0) = some P0L10140S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,10093,7,0) ∨ k = (0,10093,8,0) ∨ k = (0,10093,9,0) ∨ k = (0,10093,12,0) ∨ k = (0,10094,0,0) ∨ k = (0,10094,4,0) ∨ k = (0,10104,0,0) ∨ k = (0,10111,0,0) ∨ k = (0,10111,1,0) ∨ k = (0,10111,2,0) ∨ k = (0,10127,0,0) ∨ k = (0,10127,1,0) ∨ k = (0,10133,0,0) ∨ k = (0,10133,3,0) ∨ k = (0,10133,5,0) ∨ k = (0,10140,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L10093S7O0.box = b := Option.some.inj (sourceP0L10093S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0028.rowP0L10093S7O0 p w inside
  · subst k
    have same : P0L10093S8O0.box = b := Option.some.inj (sourceP0L10093S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0028.rowP0L10093S8O0 p w inside
  · subst k
    have same : P0L10093S9O0.box = b := Option.some.inj (sourceP0L10093S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0028.rowP0L10093S9O0 p w inside
  · subst k
    have same : P0L10093S12O0.box = b := Option.some.inj (sourceP0L10093S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0028.rowP0L10093S12O0 p w inside
  · subst k
    have same : P0L10094S0O0.box = b := Option.some.inj (sourceP0L10094S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0028.rowP0L10094S0O0 p w inside
  · subst k
    have same : P0L10094S4O0.box = b := Option.some.inj (sourceP0L10094S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0028.rowP0L10094S4O0 p w inside
  · subst k
    have same : P0L10104S0O0.box = b := Option.some.inj (sourceP0L10104S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0028.rowP0L10104S0O0 p w inside
  · subst k
    have same : P0L10111S0O0.box = b := Option.some.inj (sourceP0L10111S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0028.rowP0L10111S0O0 p w inside
  · subst k
    have same : P0L10111S1O0.box = b := Option.some.inj (sourceP0L10111S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0028.rowP0L10111S1O0 p w inside
  · subst k
    have same : P0L10111S2O0.box = b := Option.some.inj (sourceP0L10111S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0028.rowP0L10111S2O0 p w inside
  · subst k
    have same : P0L10127S0O0.box = b := Option.some.inj (sourceP0L10127S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0028.rowP0L10127S0O0 p w inside
  · subst k
    have same : P0L10127S1O0.box = b := Option.some.inj (sourceP0L10127S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0028.rowP0L10127S1O0 p w inside
  · subst k
    have same : P0L10133S0O0.box = b := Option.some.inj (sourceP0L10133S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0028.rowP0L10133S0O0 p w inside
  · subst k
    have same : P0L10133S3O0.box = b := Option.some.inj (sourceP0L10133S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0028.rowP0L10133S3O0 p w inside
  · subst k
    have same : P0L10133S5O0.box = b := Option.some.inj (sourceP0L10133S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0028.rowP0L10133S5O0 p w inside
  · subst k
    have same : P0L10140S0O0.box = b := Option.some.inj (sourceP0L10140S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0028.rowP0L10140S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0028
