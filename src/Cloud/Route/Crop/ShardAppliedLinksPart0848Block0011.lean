import Cloud.Route.Crop.AppliedLinksPart0848Block0011
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((848,3639,1,0),P848L3639S1O0.box),((848,3647,0,0),P848L3647S0O0.box),((848,3647,1,0),P848L3647S1O0.box),((848,3647,5,0),P848L3647S5O0.box),((848,3647,7,0),P848L3647S7O0.box),((848,3810,10,0),P848L3810S10O0.box),((848,3847,0,0),P848L3847S0O0.box),((848,3847,1,0),P848L3847S1O0.box),((848,3847,2,0),P848L3847S2O0.box),((848,3847,4,0),P848L3847S4O0.box),((848,3847,5,0),P848L3847S5O0.box),((848,3849,1,0),P848L3849S1O0.box),((848,3849,2,0),P848L3849S2O0.box),((848,3849,4,0),P848L3849S4O0.box),((848,3849,7,0),P848L3849S7O0.box),((848,3850,1,0),P848L3850S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP848L3639S1O0 : source (848,3639,1,0) = some P848L3639S1O0.box := by decide +kernel
theorem sourceP848L3647S0O0 : source (848,3647,0,0) = some P848L3647S0O0.box := by decide +kernel
theorem sourceP848L3647S1O0 : source (848,3647,1,0) = some P848L3647S1O0.box := by decide +kernel
theorem sourceP848L3647S5O0 : source (848,3647,5,0) = some P848L3647S5O0.box := by decide +kernel
theorem sourceP848L3647S7O0 : source (848,3647,7,0) = some P848L3647S7O0.box := by decide +kernel
theorem sourceP848L3810S10O0 : source (848,3810,10,0) = some P848L3810S10O0.box := by decide +kernel
theorem sourceP848L3847S0O0 : source (848,3847,0,0) = some P848L3847S0O0.box := by decide +kernel
theorem sourceP848L3847S1O0 : source (848,3847,1,0) = some P848L3847S1O0.box := by decide +kernel
theorem sourceP848L3847S2O0 : source (848,3847,2,0) = some P848L3847S2O0.box := by decide +kernel
theorem sourceP848L3847S4O0 : source (848,3847,4,0) = some P848L3847S4O0.box := by decide +kernel
theorem sourceP848L3847S5O0 : source (848,3847,5,0) = some P848L3847S5O0.box := by decide +kernel
theorem sourceP848L3849S1O0 : source (848,3849,1,0) = some P848L3849S1O0.box := by decide +kernel
theorem sourceP848L3849S2O0 : source (848,3849,2,0) = some P848L3849S2O0.box := by decide +kernel
theorem sourceP848L3849S4O0 : source (848,3849,4,0) = some P848L3849S4O0.box := by decide +kernel
theorem sourceP848L3849S7O0 : source (848,3849,7,0) = some P848L3849S7O0.box := by decide +kernel
theorem sourceP848L3850S1O0 : source (848,3850,1,0) = some P848L3850S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (848,3639,1,0) ∨ k = (848,3647,0,0) ∨ k = (848,3647,1,0) ∨ k = (848,3647,5,0) ∨ k = (848,3647,7,0) ∨ k = (848,3810,10,0) ∨ k = (848,3847,0,0) ∨ k = (848,3847,1,0) ∨ k = (848,3847,2,0) ∨ k = (848,3847,4,0) ∨ k = (848,3847,5,0) ∨ k = (848,3849,1,0) ∨ k = (848,3849,2,0) ∨ k = (848,3849,4,0) ∨ k = (848,3849,7,0) ∨ k = (848,3850,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0848.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P848L3639S1O0.box = b := Option.some.inj (sourceP848L3639S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0011.rowP848L3639S1O0 p w inside
  · subst k
    have same : P848L3647S0O0.box = b := Option.some.inj (sourceP848L3647S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0011.rowP848L3647S0O0 p w inside
  · subst k
    have same : P848L3647S1O0.box = b := Option.some.inj (sourceP848L3647S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0011.rowP848L3647S1O0 p w inside
  · subst k
    have same : P848L3647S5O0.box = b := Option.some.inj (sourceP848L3647S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0011.rowP848L3647S5O0 p w inside
  · subst k
    have same : P848L3647S7O0.box = b := Option.some.inj (sourceP848L3647S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0011.rowP848L3647S7O0 p w inside
  · subst k
    have same : P848L3810S10O0.box = b := Option.some.inj (sourceP848L3810S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0011.rowP848L3810S10O0 p w inside
  · subst k
    have same : P848L3847S0O0.box = b := Option.some.inj (sourceP848L3847S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0011.rowP848L3847S0O0 p w inside
  · subst k
    have same : P848L3847S1O0.box = b := Option.some.inj (sourceP848L3847S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0011.rowP848L3847S1O0 p w inside
  · subst k
    have same : P848L3847S2O0.box = b := Option.some.inj (sourceP848L3847S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0011.rowP848L3847S2O0 p w inside
  · subst k
    have same : P848L3847S4O0.box = b := Option.some.inj (sourceP848L3847S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0011.rowP848L3847S4O0 p w inside
  · subst k
    have same : P848L3847S5O0.box = b := Option.some.inj (sourceP848L3847S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0011.rowP848L3847S5O0 p w inside
  · subst k
    have same : P848L3849S1O0.box = b := Option.some.inj (sourceP848L3849S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0011.rowP848L3849S1O0 p w inside
  · subst k
    have same : P848L3849S2O0.box = b := Option.some.inj (sourceP848L3849S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0011.rowP848L3849S2O0 p w inside
  · subst k
    have same : P848L3849S4O0.box = b := Option.some.inj (sourceP848L3849S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0011.rowP848L3849S4O0 p w inside
  · subst k
    have same : P848L3849S7O0.box = b := Option.some.inj (sourceP848L3849S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0011.rowP848L3849S7O0 p w inside
  · subst k
    have same : P848L3850S1O0.box = b := Option.some.inj (sourceP848L3850S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0011.rowP848L3850S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0011
