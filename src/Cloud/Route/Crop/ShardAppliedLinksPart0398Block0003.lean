import Cloud.Route.Crop.AppliedLinksPart0398Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0398Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((398,1794,9,0),P398L1794S9O0.box),((398,1794,11,0),P398L1794S11O0.box),((398,1794,13,0),P398L1794S13O0.box),((398,1794,14,0),P398L1794S14O0.box),((398,1794,15,0),P398L1794S15O0.box),((398,1794,16,0),P398L1794S16O0.box),((398,2382,0,0),P398L2382S0O0.box),((398,2382,1,0),P398L2382S1O0.box),((398,2382,3,0),P398L2382S3O0.box),((398,2382,4,0),P398L2382S4O0.box),((398,2384,0,0),P398L2384S0O0.box),((398,2408,13,0),P398L2408S13O0.box),((398,2408,14,0),P398L2408S14O0.box),((398,2408,15,0),P398L2408S15O0.box),((398,2408,16,0),P398L2408S16O0.box),((398,2588,0,0),P398L2588S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP398L1794S9O0 : source (398,1794,9,0) = some P398L1794S9O0.box := by decide +kernel
theorem sourceP398L1794S11O0 : source (398,1794,11,0) = some P398L1794S11O0.box := by decide +kernel
theorem sourceP398L1794S13O0 : source (398,1794,13,0) = some P398L1794S13O0.box := by decide +kernel
theorem sourceP398L1794S14O0 : source (398,1794,14,0) = some P398L1794S14O0.box := by decide +kernel
theorem sourceP398L1794S15O0 : source (398,1794,15,0) = some P398L1794S15O0.box := by decide +kernel
theorem sourceP398L1794S16O0 : source (398,1794,16,0) = some P398L1794S16O0.box := by decide +kernel
theorem sourceP398L2382S0O0 : source (398,2382,0,0) = some P398L2382S0O0.box := by decide +kernel
theorem sourceP398L2382S1O0 : source (398,2382,1,0) = some P398L2382S1O0.box := by decide +kernel
theorem sourceP398L2382S3O0 : source (398,2382,3,0) = some P398L2382S3O0.box := by decide +kernel
theorem sourceP398L2382S4O0 : source (398,2382,4,0) = some P398L2382S4O0.box := by decide +kernel
theorem sourceP398L2384S0O0 : source (398,2384,0,0) = some P398L2384S0O0.box := by decide +kernel
theorem sourceP398L2408S13O0 : source (398,2408,13,0) = some P398L2408S13O0.box := by decide +kernel
theorem sourceP398L2408S14O0 : source (398,2408,14,0) = some P398L2408S14O0.box := by decide +kernel
theorem sourceP398L2408S15O0 : source (398,2408,15,0) = some P398L2408S15O0.box := by decide +kernel
theorem sourceP398L2408S16O0 : source (398,2408,16,0) = some P398L2408S16O0.box := by decide +kernel
theorem sourceP398L2588S0O0 : source (398,2588,0,0) = some P398L2588S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (398,1794,9,0) ∨ k = (398,1794,11,0) ∨ k = (398,1794,13,0) ∨ k = (398,1794,14,0) ∨ k = (398,1794,15,0) ∨ k = (398,1794,16,0) ∨ k = (398,2382,0,0) ∨ k = (398,2382,1,0) ∨ k = (398,2382,3,0) ∨ k = (398,2382,4,0) ∨ k = (398,2384,0,0) ∨ k = (398,2408,13,0) ∨ k = (398,2408,14,0) ∨ k = (398,2408,15,0) ∨ k = (398,2408,16,0) ∨ k = (398,2588,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0398.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P398L1794S9O0.box = b := Option.some.inj (sourceP398L1794S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0003.rowP398L1794S9O0 p w inside
  · subst k
    have same : P398L1794S11O0.box = b := Option.some.inj (sourceP398L1794S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0003.rowP398L1794S11O0 p w inside
  · subst k
    have same : P398L1794S13O0.box = b := Option.some.inj (sourceP398L1794S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0003.rowP398L1794S13O0 p w inside
  · subst k
    have same : P398L1794S14O0.box = b := Option.some.inj (sourceP398L1794S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0003.rowP398L1794S14O0 p w inside
  · subst k
    have same : P398L1794S15O0.box = b := Option.some.inj (sourceP398L1794S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0003.rowP398L1794S15O0 p w inside
  · subst k
    have same : P398L1794S16O0.box = b := Option.some.inj (sourceP398L1794S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0003.rowP398L1794S16O0 p w inside
  · subst k
    have same : P398L2382S0O0.box = b := Option.some.inj (sourceP398L2382S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0003.rowP398L2382S0O0 p w inside
  · subst k
    have same : P398L2382S1O0.box = b := Option.some.inj (sourceP398L2382S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0003.rowP398L2382S1O0 p w inside
  · subst k
    have same : P398L2382S3O0.box = b := Option.some.inj (sourceP398L2382S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0003.rowP398L2382S3O0 p w inside
  · subst k
    have same : P398L2382S4O0.box = b := Option.some.inj (sourceP398L2382S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0003.rowP398L2382S4O0 p w inside
  · subst k
    have same : P398L2384S0O0.box = b := Option.some.inj (sourceP398L2384S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0003.rowP398L2384S0O0 p w inside
  · subst k
    have same : P398L2408S13O0.box = b := Option.some.inj (sourceP398L2408S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0003.rowP398L2408S13O0 p w inside
  · subst k
    have same : P398L2408S14O0.box = b := Option.some.inj (sourceP398L2408S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0003.rowP398L2408S14O0 p w inside
  · subst k
    have same : P398L2408S15O0.box = b := Option.some.inj (sourceP398L2408S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0003.rowP398L2408S15O0 p w inside
  · subst k
    have same : P398L2408S16O0.box = b := Option.some.inj (sourceP398L2408S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0003.rowP398L2408S16O0 p w inside
  · subst k
    have same : P398L2588S0O0.box = b := Option.some.inj (sourceP398L2588S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0003.rowP398L2588S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0398Block0003
