import Cloud.Route.Crop.AppliedLinksPart0927Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0927Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((927,146,0,0),P927L146S0O0.box),((927,146,4,0),P927L146S4O0.box),((927,146,5,0),P927L146S5O0.box),((927,146,7,0),P927L146S7O0.box),((927,146,8,0),P927L146S8O0.box),((927,146,10,0),P927L146S10O0.box),((927,146,11,0),P927L146S11O0.box),((927,146,12,0),P927L146S12O0.box),((927,146,13,0),P927L146S13O0.box),((927,146,15,0),P927L146S15O0.box),((927,146,16,0),P927L146S16O0.box),((927,146,17,0),P927L146S17O0.box),((927,179,1,0),P927L179S1O0.box),((927,179,2,0),P927L179S2O0.box),((927,179,3,0),P927L179S3O0.box),((927,179,4,0),P927L179S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP927L146S0O0 : source (927,146,0,0) = some P927L146S0O0.box := by decide +kernel
theorem sourceP927L146S4O0 : source (927,146,4,0) = some P927L146S4O0.box := by decide +kernel
theorem sourceP927L146S5O0 : source (927,146,5,0) = some P927L146S5O0.box := by decide +kernel
theorem sourceP927L146S7O0 : source (927,146,7,0) = some P927L146S7O0.box := by decide +kernel
theorem sourceP927L146S8O0 : source (927,146,8,0) = some P927L146S8O0.box := by decide +kernel
theorem sourceP927L146S10O0 : source (927,146,10,0) = some P927L146S10O0.box := by decide +kernel
theorem sourceP927L146S11O0 : source (927,146,11,0) = some P927L146S11O0.box := by decide +kernel
theorem sourceP927L146S12O0 : source (927,146,12,0) = some P927L146S12O0.box := by decide +kernel
theorem sourceP927L146S13O0 : source (927,146,13,0) = some P927L146S13O0.box := by decide +kernel
theorem sourceP927L146S15O0 : source (927,146,15,0) = some P927L146S15O0.box := by decide +kernel
theorem sourceP927L146S16O0 : source (927,146,16,0) = some P927L146S16O0.box := by decide +kernel
theorem sourceP927L146S17O0 : source (927,146,17,0) = some P927L146S17O0.box := by decide +kernel
theorem sourceP927L179S1O0 : source (927,179,1,0) = some P927L179S1O0.box := by decide +kernel
theorem sourceP927L179S2O0 : source (927,179,2,0) = some P927L179S2O0.box := by decide +kernel
theorem sourceP927L179S3O0 : source (927,179,3,0) = some P927L179S3O0.box := by decide +kernel
theorem sourceP927L179S4O0 : source (927,179,4,0) = some P927L179S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (927,146,0,0) ∨ k = (927,146,4,0) ∨ k = (927,146,5,0) ∨ k = (927,146,7,0) ∨ k = (927,146,8,0) ∨ k = (927,146,10,0) ∨ k = (927,146,11,0) ∨ k = (927,146,12,0) ∨ k = (927,146,13,0) ∨ k = (927,146,15,0) ∨ k = (927,146,16,0) ∨ k = (927,146,17,0) ∨ k = (927,179,1,0) ∨ k = (927,179,2,0) ∨ k = (927,179,3,0) ∨ k = (927,179,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0927.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P927L146S0O0.box = b := Option.some.inj (sourceP927L146S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0927Block0000.rowP927L146S0O0 p w inside
  · subst k
    have same : P927L146S4O0.box = b := Option.some.inj (sourceP927L146S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0927Block0000.rowP927L146S4O0 p w inside
  · subst k
    have same : P927L146S5O0.box = b := Option.some.inj (sourceP927L146S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0927Block0000.rowP927L146S5O0 p w inside
  · subst k
    have same : P927L146S7O0.box = b := Option.some.inj (sourceP927L146S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0927Block0000.rowP927L146S7O0 p w inside
  · subst k
    have same : P927L146S8O0.box = b := Option.some.inj (sourceP927L146S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0927Block0000.rowP927L146S8O0 p w inside
  · subst k
    have same : P927L146S10O0.box = b := Option.some.inj (sourceP927L146S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0927Block0000.rowP927L146S10O0 p w inside
  · subst k
    have same : P927L146S11O0.box = b := Option.some.inj (sourceP927L146S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0927Block0000.rowP927L146S11O0 p w inside
  · subst k
    have same : P927L146S12O0.box = b := Option.some.inj (sourceP927L146S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0927Block0000.rowP927L146S12O0 p w inside
  · subst k
    have same : P927L146S13O0.box = b := Option.some.inj (sourceP927L146S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0927Block0000.rowP927L146S13O0 p w inside
  · subst k
    have same : P927L146S15O0.box = b := Option.some.inj (sourceP927L146S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0927Block0000.rowP927L146S15O0 p w inside
  · subst k
    have same : P927L146S16O0.box = b := Option.some.inj (sourceP927L146S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0927Block0000.rowP927L146S16O0 p w inside
  · subst k
    have same : P927L146S17O0.box = b := Option.some.inj (sourceP927L146S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0927Block0000.rowP927L146S17O0 p w inside
  · subst k
    have same : P927L179S1O0.box = b := Option.some.inj (sourceP927L179S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0927Block0000.rowP927L179S1O0 p w inside
  · subst k
    have same : P927L179S2O0.box = b := Option.some.inj (sourceP927L179S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0927Block0000.rowP927L179S2O0 p w inside
  · subst k
    have same : P927L179S3O0.box = b := Option.some.inj (sourceP927L179S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0927Block0000.rowP927L179S3O0 p w inside
  · subst k
    have same : P927L179S4O0.box = b := Option.some.inj (sourceP927L179S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0927Block0000.rowP927L179S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0927Block0000
