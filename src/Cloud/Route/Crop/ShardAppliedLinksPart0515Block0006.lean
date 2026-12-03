import Cloud.Route.Crop.AppliedLinksPart0515Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((515,1488,14,0),P515L1488S14O0.box),((515,1488,16,0),P515L1488S16O0.box),((515,1488,17,0),P515L1488S17O0.box),((515,1488,18,0),P515L1488S18O0.box),((515,1488,19,0),P515L1488S19O0.box),((515,1488,20,0),P515L1488S20O0.box),((515,1508,0,0),P515L1508S0O0.box),((515,1527,0,0),P515L1527S0O0.box),((515,1527,1,0),P515L1527S1O0.box),((515,1527,3,0),P515L1527S3O0.box),((515,1536,1,0),P515L1536S1O0.box),((515,1540,1,0),P515L1540S1O0.box),((515,1545,1,0),P515L1545S1O0.box),((515,1548,0,0),P515L1548S0O0.box),((515,1548,1,0),P515L1548S1O0.box),((515,1552,1,0),P515L1552S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP515L1488S14O0 : source (515,1488,14,0) = some P515L1488S14O0.box := by decide +kernel
theorem sourceP515L1488S16O0 : source (515,1488,16,0) = some P515L1488S16O0.box := by decide +kernel
theorem sourceP515L1488S17O0 : source (515,1488,17,0) = some P515L1488S17O0.box := by decide +kernel
theorem sourceP515L1488S18O0 : source (515,1488,18,0) = some P515L1488S18O0.box := by decide +kernel
theorem sourceP515L1488S19O0 : source (515,1488,19,0) = some P515L1488S19O0.box := by decide +kernel
theorem sourceP515L1488S20O0 : source (515,1488,20,0) = some P515L1488S20O0.box := by decide +kernel
theorem sourceP515L1508S0O0 : source (515,1508,0,0) = some P515L1508S0O0.box := by decide +kernel
theorem sourceP515L1527S0O0 : source (515,1527,0,0) = some P515L1527S0O0.box := by decide +kernel
theorem sourceP515L1527S1O0 : source (515,1527,1,0) = some P515L1527S1O0.box := by decide +kernel
theorem sourceP515L1527S3O0 : source (515,1527,3,0) = some P515L1527S3O0.box := by decide +kernel
theorem sourceP515L1536S1O0 : source (515,1536,1,0) = some P515L1536S1O0.box := by decide +kernel
theorem sourceP515L1540S1O0 : source (515,1540,1,0) = some P515L1540S1O0.box := by decide +kernel
theorem sourceP515L1545S1O0 : source (515,1545,1,0) = some P515L1545S1O0.box := by decide +kernel
theorem sourceP515L1548S0O0 : source (515,1548,0,0) = some P515L1548S0O0.box := by decide +kernel
theorem sourceP515L1548S1O0 : source (515,1548,1,0) = some P515L1548S1O0.box := by decide +kernel
theorem sourceP515L1552S1O0 : source (515,1552,1,0) = some P515L1552S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (515,1488,14,0) ∨ k = (515,1488,16,0) ∨ k = (515,1488,17,0) ∨ k = (515,1488,18,0) ∨ k = (515,1488,19,0) ∨ k = (515,1488,20,0) ∨ k = (515,1508,0,0) ∨ k = (515,1527,0,0) ∨ k = (515,1527,1,0) ∨ k = (515,1527,3,0) ∨ k = (515,1536,1,0) ∨ k = (515,1540,1,0) ∨ k = (515,1545,1,0) ∨ k = (515,1548,0,0) ∨ k = (515,1548,1,0) ∨ k = (515,1552,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0515.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P515L1488S14O0.box = b := Option.some.inj (sourceP515L1488S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0006.rowP515L1488S14O0 p w inside
  · subst k
    have same : P515L1488S16O0.box = b := Option.some.inj (sourceP515L1488S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0006.rowP515L1488S16O0 p w inside
  · subst k
    have same : P515L1488S17O0.box = b := Option.some.inj (sourceP515L1488S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0006.rowP515L1488S17O0 p w inside
  · subst k
    have same : P515L1488S18O0.box = b := Option.some.inj (sourceP515L1488S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0006.rowP515L1488S18O0 p w inside
  · subst k
    have same : P515L1488S19O0.box = b := Option.some.inj (sourceP515L1488S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0006.rowP515L1488S19O0 p w inside
  · subst k
    have same : P515L1488S20O0.box = b := Option.some.inj (sourceP515L1488S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0006.rowP515L1488S20O0 p w inside
  · subst k
    have same : P515L1508S0O0.box = b := Option.some.inj (sourceP515L1508S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0006.rowP515L1508S0O0 p w inside
  · subst k
    have same : P515L1527S0O0.box = b := Option.some.inj (sourceP515L1527S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0006.rowP515L1527S0O0 p w inside
  · subst k
    have same : P515L1527S1O0.box = b := Option.some.inj (sourceP515L1527S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0006.rowP515L1527S1O0 p w inside
  · subst k
    have same : P515L1527S3O0.box = b := Option.some.inj (sourceP515L1527S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0006.rowP515L1527S3O0 p w inside
  · subst k
    have same : P515L1536S1O0.box = b := Option.some.inj (sourceP515L1536S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0006.rowP515L1536S1O0 p w inside
  · subst k
    have same : P515L1540S1O0.box = b := Option.some.inj (sourceP515L1540S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0006.rowP515L1540S1O0 p w inside
  · subst k
    have same : P515L1545S1O0.box = b := Option.some.inj (sourceP515L1545S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0006.rowP515L1545S1O0 p w inside
  · subst k
    have same : P515L1548S0O0.box = b := Option.some.inj (sourceP515L1548S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0006.rowP515L1548S0O0 p w inside
  · subst k
    have same : P515L1548S1O0.box = b := Option.some.inj (sourceP515L1548S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0006.rowP515L1548S1O0 p w inside
  · subst k
    have same : P515L1552S1O0.box = b := Option.some.inj (sourceP515L1552S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0006.rowP515L1552S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0006
