import Cloud.Route.Crop.AppliedLinksPart0270Block0015
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0015
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,7874,14,0),P270L7874S14O0.box),((270,7874,15,0),P270L7874S15O0.box),((270,7875,0,0),P270L7875S0O0.box),((270,7875,3,0),P270L7875S3O0.box),((270,7875,4,0),P270L7875S4O0.box),((270,7875,5,0),P270L7875S5O0.box),((270,7875,7,0),P270L7875S7O0.box),((270,7876,4,0),P270L7876S4O0.box),((270,7879,0,0),P270L7879S0O0.box),((270,7879,1,0),P270L7879S1O0.box),((270,7879,2,0),P270L7879S2O0.box),((270,7879,9,0),P270L7879S9O0.box),((270,7879,14,0),P270L7879S14O0.box),((270,7887,0,0),P270L7887S0O0.box),((270,7887,2,0),P270L7887S2O0.box),((270,7887,16,0),P270L7887S16O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L7874S14O0 : source (270,7874,14,0) = some P270L7874S14O0.box := by decide +kernel
theorem sourceP270L7874S15O0 : source (270,7874,15,0) = some P270L7874S15O0.box := by decide +kernel
theorem sourceP270L7875S0O0 : source (270,7875,0,0) = some P270L7875S0O0.box := by decide +kernel
theorem sourceP270L7875S3O0 : source (270,7875,3,0) = some P270L7875S3O0.box := by decide +kernel
theorem sourceP270L7875S4O0 : source (270,7875,4,0) = some P270L7875S4O0.box := by decide +kernel
theorem sourceP270L7875S5O0 : source (270,7875,5,0) = some P270L7875S5O0.box := by decide +kernel
theorem sourceP270L7875S7O0 : source (270,7875,7,0) = some P270L7875S7O0.box := by decide +kernel
theorem sourceP270L7876S4O0 : source (270,7876,4,0) = some P270L7876S4O0.box := by decide +kernel
theorem sourceP270L7879S0O0 : source (270,7879,0,0) = some P270L7879S0O0.box := by decide +kernel
theorem sourceP270L7879S1O0 : source (270,7879,1,0) = some P270L7879S1O0.box := by decide +kernel
theorem sourceP270L7879S2O0 : source (270,7879,2,0) = some P270L7879S2O0.box := by decide +kernel
theorem sourceP270L7879S9O0 : source (270,7879,9,0) = some P270L7879S9O0.box := by decide +kernel
theorem sourceP270L7879S14O0 : source (270,7879,14,0) = some P270L7879S14O0.box := by decide +kernel
theorem sourceP270L7887S0O0 : source (270,7887,0,0) = some P270L7887S0O0.box := by decide +kernel
theorem sourceP270L7887S2O0 : source (270,7887,2,0) = some P270L7887S2O0.box := by decide +kernel
theorem sourceP270L7887S16O0 : source (270,7887,16,0) = some P270L7887S16O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,7874,14,0) ∨ k = (270,7874,15,0) ∨ k = (270,7875,0,0) ∨ k = (270,7875,3,0) ∨ k = (270,7875,4,0) ∨ k = (270,7875,5,0) ∨ k = (270,7875,7,0) ∨ k = (270,7876,4,0) ∨ k = (270,7879,0,0) ∨ k = (270,7879,1,0) ∨ k = (270,7879,2,0) ∨ k = (270,7879,9,0) ∨ k = (270,7879,14,0) ∨ k = (270,7887,0,0) ∨ k = (270,7887,2,0) ∨ k = (270,7887,16,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L7874S14O0.box = b := Option.some.inj (sourceP270L7874S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0015.rowP270L7874S14O0 p w inside
  · subst k
    have same : P270L7874S15O0.box = b := Option.some.inj (sourceP270L7874S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0015.rowP270L7874S15O0 p w inside
  · subst k
    have same : P270L7875S0O0.box = b := Option.some.inj (sourceP270L7875S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0015.rowP270L7875S0O0 p w inside
  · subst k
    have same : P270L7875S3O0.box = b := Option.some.inj (sourceP270L7875S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0015.rowP270L7875S3O0 p w inside
  · subst k
    have same : P270L7875S4O0.box = b := Option.some.inj (sourceP270L7875S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0015.rowP270L7875S4O0 p w inside
  · subst k
    have same : P270L7875S5O0.box = b := Option.some.inj (sourceP270L7875S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0015.rowP270L7875S5O0 p w inside
  · subst k
    have same : P270L7875S7O0.box = b := Option.some.inj (sourceP270L7875S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0015.rowP270L7875S7O0 p w inside
  · subst k
    have same : P270L7876S4O0.box = b := Option.some.inj (sourceP270L7876S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0015.rowP270L7876S4O0 p w inside
  · subst k
    have same : P270L7879S0O0.box = b := Option.some.inj (sourceP270L7879S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0015.rowP270L7879S0O0 p w inside
  · subst k
    have same : P270L7879S1O0.box = b := Option.some.inj (sourceP270L7879S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0015.rowP270L7879S1O0 p w inside
  · subst k
    have same : P270L7879S2O0.box = b := Option.some.inj (sourceP270L7879S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0015.rowP270L7879S2O0 p w inside
  · subst k
    have same : P270L7879S9O0.box = b := Option.some.inj (sourceP270L7879S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0015.rowP270L7879S9O0 p w inside
  · subst k
    have same : P270L7879S14O0.box = b := Option.some.inj (sourceP270L7879S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0015.rowP270L7879S14O0 p w inside
  · subst k
    have same : P270L7887S0O0.box = b := Option.some.inj (sourceP270L7887S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0015.rowP270L7887S0O0 p w inside
  · subst k
    have same : P270L7887S2O0.box = b := Option.some.inj (sourceP270L7887S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0015.rowP270L7887S2O0 p w inside
  · subst k
    have same : P270L7887S16O0.box = b := Option.some.inj (sourceP270L7887S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0015.rowP270L7887S16O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0015
