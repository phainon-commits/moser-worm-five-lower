import Cloud.Route.Crop.AppliedLinksPart0515Block0016
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0016
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((515,2177,7,0),P515L2177S7O0.box),((515,2177,8,0),P515L2177S8O0.box),((515,2177,9,0),P515L2177S9O0.box),((515,2177,10,0),P515L2177S10O0.box),((515,2177,11,0),P515L2177S11O0.box),((515,2177,12,0),P515L2177S12O0.box),((515,2177,13,0),P515L2177S13O0.box),((515,2177,14,0),P515L2177S14O0.box),((515,2177,15,0),P515L2177S15O0.box),((515,2178,1,0),P515L2178S1O0.box),((515,2178,2,0),P515L2178S2O0.box),((515,2178,3,0),P515L2178S3O0.box),((515,2178,4,0),P515L2178S4O0.box),((515,2178,5,0),P515L2178S5O0.box),((515,2178,6,0),P515L2178S6O0.box),((515,2178,7,0),P515L2178S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP515L2177S7O0 : source (515,2177,7,0) = some P515L2177S7O0.box := by decide +kernel
theorem sourceP515L2177S8O0 : source (515,2177,8,0) = some P515L2177S8O0.box := by decide +kernel
theorem sourceP515L2177S9O0 : source (515,2177,9,0) = some P515L2177S9O0.box := by decide +kernel
theorem sourceP515L2177S10O0 : source (515,2177,10,0) = some P515L2177S10O0.box := by decide +kernel
theorem sourceP515L2177S11O0 : source (515,2177,11,0) = some P515L2177S11O0.box := by decide +kernel
theorem sourceP515L2177S12O0 : source (515,2177,12,0) = some P515L2177S12O0.box := by decide +kernel
theorem sourceP515L2177S13O0 : source (515,2177,13,0) = some P515L2177S13O0.box := by decide +kernel
theorem sourceP515L2177S14O0 : source (515,2177,14,0) = some P515L2177S14O0.box := by decide +kernel
theorem sourceP515L2177S15O0 : source (515,2177,15,0) = some P515L2177S15O0.box := by decide +kernel
theorem sourceP515L2178S1O0 : source (515,2178,1,0) = some P515L2178S1O0.box := by decide +kernel
theorem sourceP515L2178S2O0 : source (515,2178,2,0) = some P515L2178S2O0.box := by decide +kernel
theorem sourceP515L2178S3O0 : source (515,2178,3,0) = some P515L2178S3O0.box := by decide +kernel
theorem sourceP515L2178S4O0 : source (515,2178,4,0) = some P515L2178S4O0.box := by decide +kernel
theorem sourceP515L2178S5O0 : source (515,2178,5,0) = some P515L2178S5O0.box := by decide +kernel
theorem sourceP515L2178S6O0 : source (515,2178,6,0) = some P515L2178S6O0.box := by decide +kernel
theorem sourceP515L2178S7O0 : source (515,2178,7,0) = some P515L2178S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (515,2177,7,0) ∨ k = (515,2177,8,0) ∨ k = (515,2177,9,0) ∨ k = (515,2177,10,0) ∨ k = (515,2177,11,0) ∨ k = (515,2177,12,0) ∨ k = (515,2177,13,0) ∨ k = (515,2177,14,0) ∨ k = (515,2177,15,0) ∨ k = (515,2178,1,0) ∨ k = (515,2178,2,0) ∨ k = (515,2178,3,0) ∨ k = (515,2178,4,0) ∨ k = (515,2178,5,0) ∨ k = (515,2178,6,0) ∨ k = (515,2178,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0515.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P515L2177S7O0.box = b := Option.some.inj (sourceP515L2177S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0016.rowP515L2177S7O0 p w inside
  · subst k
    have same : P515L2177S8O0.box = b := Option.some.inj (sourceP515L2177S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0016.rowP515L2177S8O0 p w inside
  · subst k
    have same : P515L2177S9O0.box = b := Option.some.inj (sourceP515L2177S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0016.rowP515L2177S9O0 p w inside
  · subst k
    have same : P515L2177S10O0.box = b := Option.some.inj (sourceP515L2177S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0016.rowP515L2177S10O0 p w inside
  · subst k
    have same : P515L2177S11O0.box = b := Option.some.inj (sourceP515L2177S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0016.rowP515L2177S11O0 p w inside
  · subst k
    have same : P515L2177S12O0.box = b := Option.some.inj (sourceP515L2177S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0016.rowP515L2177S12O0 p w inside
  · subst k
    have same : P515L2177S13O0.box = b := Option.some.inj (sourceP515L2177S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0016.rowP515L2177S13O0 p w inside
  · subst k
    have same : P515L2177S14O0.box = b := Option.some.inj (sourceP515L2177S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0016.rowP515L2177S14O0 p w inside
  · subst k
    have same : P515L2177S15O0.box = b := Option.some.inj (sourceP515L2177S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0016.rowP515L2177S15O0 p w inside
  · subst k
    have same : P515L2178S1O0.box = b := Option.some.inj (sourceP515L2178S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0016.rowP515L2178S1O0 p w inside
  · subst k
    have same : P515L2178S2O0.box = b := Option.some.inj (sourceP515L2178S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0016.rowP515L2178S2O0 p w inside
  · subst k
    have same : P515L2178S3O0.box = b := Option.some.inj (sourceP515L2178S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0016.rowP515L2178S3O0 p w inside
  · subst k
    have same : P515L2178S4O0.box = b := Option.some.inj (sourceP515L2178S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0016.rowP515L2178S4O0 p w inside
  · subst k
    have same : P515L2178S5O0.box = b := Option.some.inj (sourceP515L2178S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0016.rowP515L2178S5O0 p w inside
  · subst k
    have same : P515L2178S6O0.box = b := Option.some.inj (sourceP515L2178S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0016.rowP515L2178S6O0 p w inside
  · subst k
    have same : P515L2178S7O0.box = b := Option.some.inj (sourceP515L2178S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0016.rowP515L2178S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0016
