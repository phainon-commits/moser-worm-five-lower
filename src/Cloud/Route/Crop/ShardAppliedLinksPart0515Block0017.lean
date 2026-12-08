import Cloud.Route.Crop.AppliedLinksPart0515Block0017
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0017
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((515,2178,8,0),P515L2178S8O0.box),((515,2178,9,0),P515L2178S9O0.box),((515,2178,10,0),P515L2178S10O0.box),((515,2178,11,0),P515L2178S11O0.box),((515,2178,12,0),P515L2178S12O0.box),((515,2178,13,0),P515L2178S13O0.box),((515,2178,14,0),P515L2178S14O0.box),((515,2178,15,0),P515L2178S15O0.box),((515,2178,16,0),P515L2178S16O0.box),((515,2179,1,0),P515L2179S1O0.box),((515,2179,2,0),P515L2179S2O0.box),((515,2179,3,0),P515L2179S3O0.box),((515,2179,8,0),P515L2179S8O0.box),((515,2179,9,0),P515L2179S9O0.box),((515,2179,10,0),P515L2179S10O0.box),((515,2179,11,0),P515L2179S11O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP515L2178S8O0 : source (515,2178,8,0) = some P515L2178S8O0.box := by decide +kernel
theorem sourceP515L2178S9O0 : source (515,2178,9,0) = some P515L2178S9O0.box := by decide +kernel
theorem sourceP515L2178S10O0 : source (515,2178,10,0) = some P515L2178S10O0.box := by decide +kernel
theorem sourceP515L2178S11O0 : source (515,2178,11,0) = some P515L2178S11O0.box := by decide +kernel
theorem sourceP515L2178S12O0 : source (515,2178,12,0) = some P515L2178S12O0.box := by decide +kernel
theorem sourceP515L2178S13O0 : source (515,2178,13,0) = some P515L2178S13O0.box := by decide +kernel
theorem sourceP515L2178S14O0 : source (515,2178,14,0) = some P515L2178S14O0.box := by decide +kernel
theorem sourceP515L2178S15O0 : source (515,2178,15,0) = some P515L2178S15O0.box := by decide +kernel
theorem sourceP515L2178S16O0 : source (515,2178,16,0) = some P515L2178S16O0.box := by decide +kernel
theorem sourceP515L2179S1O0 : source (515,2179,1,0) = some P515L2179S1O0.box := by decide +kernel
theorem sourceP515L2179S2O0 : source (515,2179,2,0) = some P515L2179S2O0.box := by decide +kernel
theorem sourceP515L2179S3O0 : source (515,2179,3,0) = some P515L2179S3O0.box := by decide +kernel
theorem sourceP515L2179S8O0 : source (515,2179,8,0) = some P515L2179S8O0.box := by decide +kernel
theorem sourceP515L2179S9O0 : source (515,2179,9,0) = some P515L2179S9O0.box := by decide +kernel
theorem sourceP515L2179S10O0 : source (515,2179,10,0) = some P515L2179S10O0.box := by decide +kernel
theorem sourceP515L2179S11O0 : source (515,2179,11,0) = some P515L2179S11O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (515,2178,8,0) ∨ k = (515,2178,9,0) ∨ k = (515,2178,10,0) ∨ k = (515,2178,11,0) ∨ k = (515,2178,12,0) ∨ k = (515,2178,13,0) ∨ k = (515,2178,14,0) ∨ k = (515,2178,15,0) ∨ k = (515,2178,16,0) ∨ k = (515,2179,1,0) ∨ k = (515,2179,2,0) ∨ k = (515,2179,3,0) ∨ k = (515,2179,8,0) ∨ k = (515,2179,9,0) ∨ k = (515,2179,10,0) ∨ k = (515,2179,11,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0515.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P515L2178S8O0.box = b := Option.some.inj (sourceP515L2178S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0017.rowP515L2178S8O0 p w inside
  · subst k
    have same : P515L2178S9O0.box = b := Option.some.inj (sourceP515L2178S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0017.rowP515L2178S9O0 p w inside
  · subst k
    have same : P515L2178S10O0.box = b := Option.some.inj (sourceP515L2178S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0017.rowP515L2178S10O0 p w inside
  · subst k
    have same : P515L2178S11O0.box = b := Option.some.inj (sourceP515L2178S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0017.rowP515L2178S11O0 p w inside
  · subst k
    have same : P515L2178S12O0.box = b := Option.some.inj (sourceP515L2178S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0017.rowP515L2178S12O0 p w inside
  · subst k
    have same : P515L2178S13O0.box = b := Option.some.inj (sourceP515L2178S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0017.rowP515L2178S13O0 p w inside
  · subst k
    have same : P515L2178S14O0.box = b := Option.some.inj (sourceP515L2178S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0017.rowP515L2178S14O0 p w inside
  · subst k
    have same : P515L2178S15O0.box = b := Option.some.inj (sourceP515L2178S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0017.rowP515L2178S15O0 p w inside
  · subst k
    have same : P515L2178S16O0.box = b := Option.some.inj (sourceP515L2178S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0017.rowP515L2178S16O0 p w inside
  · subst k
    have same : P515L2179S1O0.box = b := Option.some.inj (sourceP515L2179S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0017.rowP515L2179S1O0 p w inside
  · subst k
    have same : P515L2179S2O0.box = b := Option.some.inj (sourceP515L2179S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0017.rowP515L2179S2O0 p w inside
  · subst k
    have same : P515L2179S3O0.box = b := Option.some.inj (sourceP515L2179S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0017.rowP515L2179S3O0 p w inside
  · subst k
    have same : P515L2179S8O0.box = b := Option.some.inj (sourceP515L2179S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0017.rowP515L2179S8O0 p w inside
  · subst k
    have same : P515L2179S9O0.box = b := Option.some.inj (sourceP515L2179S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0017.rowP515L2179S9O0 p w inside
  · subst k
    have same : P515L2179S10O0.box = b := Option.some.inj (sourceP515L2179S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0017.rowP515L2179S10O0 p w inside
  · subst k
    have same : P515L2179S11O0.box = b := Option.some.inj (sourceP515L2179S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0017.rowP515L2179S11O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0017
