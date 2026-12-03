import Cloud.Route.Crop.AppliedLinksPart0898Block0010
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((898,2260,9,0),P898L2260S9O0.box),((898,2260,10,0),P898L2260S10O0.box),((898,2261,0,0),P898L2261S0O0.box),((898,2261,1,0),P898L2261S1O0.box),((898,2261,2,0),P898L2261S2O0.box),((898,2261,5,0),P898L2261S5O0.box),((898,2261,6,0),P898L2261S6O0.box),((898,2261,7,0),P898L2261S7O0.box),((898,2261,8,0),P898L2261S8O0.box),((898,2261,9,0),P898L2261S9O0.box),((898,2261,10,0),P898L2261S10O0.box),((898,2261,11,0),P898L2261S11O0.box),((898,2261,12,0),P898L2261S12O0.box),((898,2261,13,0),P898L2261S13O0.box),((898,2261,14,0),P898L2261S14O0.box),((898,2261,15,0),P898L2261S15O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP898L2260S9O0 : source (898,2260,9,0) = some P898L2260S9O0.box := by decide +kernel
theorem sourceP898L2260S10O0 : source (898,2260,10,0) = some P898L2260S10O0.box := by decide +kernel
theorem sourceP898L2261S0O0 : source (898,2261,0,0) = some P898L2261S0O0.box := by decide +kernel
theorem sourceP898L2261S1O0 : source (898,2261,1,0) = some P898L2261S1O0.box := by decide +kernel
theorem sourceP898L2261S2O0 : source (898,2261,2,0) = some P898L2261S2O0.box := by decide +kernel
theorem sourceP898L2261S5O0 : source (898,2261,5,0) = some P898L2261S5O0.box := by decide +kernel
theorem sourceP898L2261S6O0 : source (898,2261,6,0) = some P898L2261S6O0.box := by decide +kernel
theorem sourceP898L2261S7O0 : source (898,2261,7,0) = some P898L2261S7O0.box := by decide +kernel
theorem sourceP898L2261S8O0 : source (898,2261,8,0) = some P898L2261S8O0.box := by decide +kernel
theorem sourceP898L2261S9O0 : source (898,2261,9,0) = some P898L2261S9O0.box := by decide +kernel
theorem sourceP898L2261S10O0 : source (898,2261,10,0) = some P898L2261S10O0.box := by decide +kernel
theorem sourceP898L2261S11O0 : source (898,2261,11,0) = some P898L2261S11O0.box := by decide +kernel
theorem sourceP898L2261S12O0 : source (898,2261,12,0) = some P898L2261S12O0.box := by decide +kernel
theorem sourceP898L2261S13O0 : source (898,2261,13,0) = some P898L2261S13O0.box := by decide +kernel
theorem sourceP898L2261S14O0 : source (898,2261,14,0) = some P898L2261S14O0.box := by decide +kernel
theorem sourceP898L2261S15O0 : source (898,2261,15,0) = some P898L2261S15O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (898,2260,9,0) ∨ k = (898,2260,10,0) ∨ k = (898,2261,0,0) ∨ k = (898,2261,1,0) ∨ k = (898,2261,2,0) ∨ k = (898,2261,5,0) ∨ k = (898,2261,6,0) ∨ k = (898,2261,7,0) ∨ k = (898,2261,8,0) ∨ k = (898,2261,9,0) ∨ k = (898,2261,10,0) ∨ k = (898,2261,11,0) ∨ k = (898,2261,12,0) ∨ k = (898,2261,13,0) ∨ k = (898,2261,14,0) ∨ k = (898,2261,15,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0898.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P898L2260S9O0.box = b := Option.some.inj (sourceP898L2260S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0010.rowP898L2260S9O0 p w inside
  · subst k
    have same : P898L2260S10O0.box = b := Option.some.inj (sourceP898L2260S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0010.rowP898L2260S10O0 p w inside
  · subst k
    have same : P898L2261S0O0.box = b := Option.some.inj (sourceP898L2261S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0010.rowP898L2261S0O0 p w inside
  · subst k
    have same : P898L2261S1O0.box = b := Option.some.inj (sourceP898L2261S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0010.rowP898L2261S1O0 p w inside
  · subst k
    have same : P898L2261S2O0.box = b := Option.some.inj (sourceP898L2261S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0010.rowP898L2261S2O0 p w inside
  · subst k
    have same : P898L2261S5O0.box = b := Option.some.inj (sourceP898L2261S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0010.rowP898L2261S5O0 p w inside
  · subst k
    have same : P898L2261S6O0.box = b := Option.some.inj (sourceP898L2261S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0010.rowP898L2261S6O0 p w inside
  · subst k
    have same : P898L2261S7O0.box = b := Option.some.inj (sourceP898L2261S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0010.rowP898L2261S7O0 p w inside
  · subst k
    have same : P898L2261S8O0.box = b := Option.some.inj (sourceP898L2261S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0010.rowP898L2261S8O0 p w inside
  · subst k
    have same : P898L2261S9O0.box = b := Option.some.inj (sourceP898L2261S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0010.rowP898L2261S9O0 p w inside
  · subst k
    have same : P898L2261S10O0.box = b := Option.some.inj (sourceP898L2261S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0010.rowP898L2261S10O0 p w inside
  · subst k
    have same : P898L2261S11O0.box = b := Option.some.inj (sourceP898L2261S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0010.rowP898L2261S11O0 p w inside
  · subst k
    have same : P898L2261S12O0.box = b := Option.some.inj (sourceP898L2261S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0010.rowP898L2261S12O0 p w inside
  · subst k
    have same : P898L2261S13O0.box = b := Option.some.inj (sourceP898L2261S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0010.rowP898L2261S13O0 p w inside
  · subst k
    have same : P898L2261S14O0.box = b := Option.some.inj (sourceP898L2261S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0010.rowP898L2261S14O0 p w inside
  · subst k
    have same : P898L2261S15O0.box = b := Option.some.inj (sourceP898L2261S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0010.rowP898L2261S15O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0010
