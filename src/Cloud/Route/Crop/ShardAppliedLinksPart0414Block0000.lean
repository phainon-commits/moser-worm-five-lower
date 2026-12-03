import Cloud.Route.Crop.AppliedLinksPart0414Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0414Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((414,84,0,0),P414L84S0O0.box),((414,84,1,0),P414L84S1O0.box),((414,114,0,0),P414L114S0O0.box),((414,114,1,0),P414L114S1O0.box),((414,114,2,0),P414L114S2O0.box),((414,114,3,0),P414L114S3O0.box),((414,114,4,0),P414L114S4O0.box),((414,114,5,0),P414L114S5O0.box),((414,114,6,0),P414L114S6O0.box),((414,114,7,0),P414L114S7O0.box),((414,297,0,0),P414L297S0O0.box),((414,311,2,0),P414L311S2O0.box),((414,329,1,0),P414L329S1O0.box),((414,336,0,0),P414L336S0O0.box),((414,336,1,0),P414L336S1O0.box),((414,770,1,0),P414L770S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP414L84S0O0 : source (414,84,0,0) = some P414L84S0O0.box := by decide +kernel
theorem sourceP414L84S1O0 : source (414,84,1,0) = some P414L84S1O0.box := by decide +kernel
theorem sourceP414L114S0O0 : source (414,114,0,0) = some P414L114S0O0.box := by decide +kernel
theorem sourceP414L114S1O0 : source (414,114,1,0) = some P414L114S1O0.box := by decide +kernel
theorem sourceP414L114S2O0 : source (414,114,2,0) = some P414L114S2O0.box := by decide +kernel
theorem sourceP414L114S3O0 : source (414,114,3,0) = some P414L114S3O0.box := by decide +kernel
theorem sourceP414L114S4O0 : source (414,114,4,0) = some P414L114S4O0.box := by decide +kernel
theorem sourceP414L114S5O0 : source (414,114,5,0) = some P414L114S5O0.box := by decide +kernel
theorem sourceP414L114S6O0 : source (414,114,6,0) = some P414L114S6O0.box := by decide +kernel
theorem sourceP414L114S7O0 : source (414,114,7,0) = some P414L114S7O0.box := by decide +kernel
theorem sourceP414L297S0O0 : source (414,297,0,0) = some P414L297S0O0.box := by decide +kernel
theorem sourceP414L311S2O0 : source (414,311,2,0) = some P414L311S2O0.box := by decide +kernel
theorem sourceP414L329S1O0 : source (414,329,1,0) = some P414L329S1O0.box := by decide +kernel
theorem sourceP414L336S0O0 : source (414,336,0,0) = some P414L336S0O0.box := by decide +kernel
theorem sourceP414L336S1O0 : source (414,336,1,0) = some P414L336S1O0.box := by decide +kernel
theorem sourceP414L770S1O0 : source (414,770,1,0) = some P414L770S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (414,84,0,0) ∨ k = (414,84,1,0) ∨ k = (414,114,0,0) ∨ k = (414,114,1,0) ∨ k = (414,114,2,0) ∨ k = (414,114,3,0) ∨ k = (414,114,4,0) ∨ k = (414,114,5,0) ∨ k = (414,114,6,0) ∨ k = (414,114,7,0) ∨ k = (414,297,0,0) ∨ k = (414,311,2,0) ∨ k = (414,329,1,0) ∨ k = (414,336,0,0) ∨ k = (414,336,1,0) ∨ k = (414,770,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0414.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P414L84S0O0.box = b := Option.some.inj (sourceP414L84S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0000.rowP414L84S0O0 p w inside
  · subst k
    have same : P414L84S1O0.box = b := Option.some.inj (sourceP414L84S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0000.rowP414L84S1O0 p w inside
  · subst k
    have same : P414L114S0O0.box = b := Option.some.inj (sourceP414L114S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0000.rowP414L114S0O0 p w inside
  · subst k
    have same : P414L114S1O0.box = b := Option.some.inj (sourceP414L114S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0000.rowP414L114S1O0 p w inside
  · subst k
    have same : P414L114S2O0.box = b := Option.some.inj (sourceP414L114S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0000.rowP414L114S2O0 p w inside
  · subst k
    have same : P414L114S3O0.box = b := Option.some.inj (sourceP414L114S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0000.rowP414L114S3O0 p w inside
  · subst k
    have same : P414L114S4O0.box = b := Option.some.inj (sourceP414L114S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0000.rowP414L114S4O0 p w inside
  · subst k
    have same : P414L114S5O0.box = b := Option.some.inj (sourceP414L114S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0000.rowP414L114S5O0 p w inside
  · subst k
    have same : P414L114S6O0.box = b := Option.some.inj (sourceP414L114S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0000.rowP414L114S6O0 p w inside
  · subst k
    have same : P414L114S7O0.box = b := Option.some.inj (sourceP414L114S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0000.rowP414L114S7O0 p w inside
  · subst k
    have same : P414L297S0O0.box = b := Option.some.inj (sourceP414L297S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0000.rowP414L297S0O0 p w inside
  · subst k
    have same : P414L311S2O0.box = b := Option.some.inj (sourceP414L311S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0000.rowP414L311S2O0 p w inside
  · subst k
    have same : P414L329S1O0.box = b := Option.some.inj (sourceP414L329S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0000.rowP414L329S1O0 p w inside
  · subst k
    have same : P414L336S0O0.box = b := Option.some.inj (sourceP414L336S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0000.rowP414L336S0O0 p w inside
  · subst k
    have same : P414L336S1O0.box = b := Option.some.inj (sourceP414L336S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0000.rowP414L336S1O0 p w inside
  · subst k
    have same : P414L770S1O0.box = b := Option.some.inj (sourceP414L770S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0000.rowP414L770S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0414Block0000
