import Cloud.Route.Crop.AppliedLinksPart0768Block0165
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0165
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,28269,14,0),P768L28269S14O0.box),((768,28269,15,0),P768L28269S15O0.box),((768,28281,6,0),P768L28281S6O0.box),((768,28287,4,0),P768L28287S4O0.box),((768,28288,5,0),P768L28288S5O0.box),((768,28289,5,0),P768L28289S5O0.box),((768,28289,6,0),P768L28289S6O0.box),((768,28297,4,0),P768L28297S4O0.box),((768,28298,5,0),P768L28298S5O0.box),((768,28298,6,0),P768L28298S6O0.box),((768,28307,5,0),P768L28307S5O0.box),((768,28307,6,0),P768L28307S6O0.box),((768,28331,6,0),P768L28331S6O0.box),((768,28341,4,0),P768L28341S4O0.box),((768,28388,1,0),P768L28388S1O0.box),((768,28388,2,0),P768L28388S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L28269S14O0 : source (768,28269,14,0) = some P768L28269S14O0.box := by decide +kernel
theorem sourceP768L28269S15O0 : source (768,28269,15,0) = some P768L28269S15O0.box := by decide +kernel
theorem sourceP768L28281S6O0 : source (768,28281,6,0) = some P768L28281S6O0.box := by decide +kernel
theorem sourceP768L28287S4O0 : source (768,28287,4,0) = some P768L28287S4O0.box := by decide +kernel
theorem sourceP768L28288S5O0 : source (768,28288,5,0) = some P768L28288S5O0.box := by decide +kernel
theorem sourceP768L28289S5O0 : source (768,28289,5,0) = some P768L28289S5O0.box := by decide +kernel
theorem sourceP768L28289S6O0 : source (768,28289,6,0) = some P768L28289S6O0.box := by decide +kernel
theorem sourceP768L28297S4O0 : source (768,28297,4,0) = some P768L28297S4O0.box := by decide +kernel
theorem sourceP768L28298S5O0 : source (768,28298,5,0) = some P768L28298S5O0.box := by decide +kernel
theorem sourceP768L28298S6O0 : source (768,28298,6,0) = some P768L28298S6O0.box := by decide +kernel
theorem sourceP768L28307S5O0 : source (768,28307,5,0) = some P768L28307S5O0.box := by decide +kernel
theorem sourceP768L28307S6O0 : source (768,28307,6,0) = some P768L28307S6O0.box := by decide +kernel
theorem sourceP768L28331S6O0 : source (768,28331,6,0) = some P768L28331S6O0.box := by decide +kernel
theorem sourceP768L28341S4O0 : source (768,28341,4,0) = some P768L28341S4O0.box := by decide +kernel
theorem sourceP768L28388S1O0 : source (768,28388,1,0) = some P768L28388S1O0.box := by decide +kernel
theorem sourceP768L28388S2O0 : source (768,28388,2,0) = some P768L28388S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,28269,14,0) ∨ k = (768,28269,15,0) ∨ k = (768,28281,6,0) ∨ k = (768,28287,4,0) ∨ k = (768,28288,5,0) ∨ k = (768,28289,5,0) ∨ k = (768,28289,6,0) ∨ k = (768,28297,4,0) ∨ k = (768,28298,5,0) ∨ k = (768,28298,6,0) ∨ k = (768,28307,5,0) ∨ k = (768,28307,6,0) ∨ k = (768,28331,6,0) ∨ k = (768,28341,4,0) ∨ k = (768,28388,1,0) ∨ k = (768,28388,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L28269S14O0.box = b := Option.some.inj (sourceP768L28269S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0165.rowP768L28269S14O0 p w inside
  · subst k
    have same : P768L28269S15O0.box = b := Option.some.inj (sourceP768L28269S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0165.rowP768L28269S15O0 p w inside
  · subst k
    have same : P768L28281S6O0.box = b := Option.some.inj (sourceP768L28281S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0165.rowP768L28281S6O0 p w inside
  · subst k
    have same : P768L28287S4O0.box = b := Option.some.inj (sourceP768L28287S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0165.rowP768L28287S4O0 p w inside
  · subst k
    have same : P768L28288S5O0.box = b := Option.some.inj (sourceP768L28288S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0165.rowP768L28288S5O0 p w inside
  · subst k
    have same : P768L28289S5O0.box = b := Option.some.inj (sourceP768L28289S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0165.rowP768L28289S5O0 p w inside
  · subst k
    have same : P768L28289S6O0.box = b := Option.some.inj (sourceP768L28289S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0165.rowP768L28289S6O0 p w inside
  · subst k
    have same : P768L28297S4O0.box = b := Option.some.inj (sourceP768L28297S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0165.rowP768L28297S4O0 p w inside
  · subst k
    have same : P768L28298S5O0.box = b := Option.some.inj (sourceP768L28298S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0165.rowP768L28298S5O0 p w inside
  · subst k
    have same : P768L28298S6O0.box = b := Option.some.inj (sourceP768L28298S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0165.rowP768L28298S6O0 p w inside
  · subst k
    have same : P768L28307S5O0.box = b := Option.some.inj (sourceP768L28307S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0165.rowP768L28307S5O0 p w inside
  · subst k
    have same : P768L28307S6O0.box = b := Option.some.inj (sourceP768L28307S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0165.rowP768L28307S6O0 p w inside
  · subst k
    have same : P768L28331S6O0.box = b := Option.some.inj (sourceP768L28331S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0165.rowP768L28331S6O0 p w inside
  · subst k
    have same : P768L28341S4O0.box = b := Option.some.inj (sourceP768L28341S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0165.rowP768L28341S4O0 p w inside
  · subst k
    have same : P768L28388S1O0.box = b := Option.some.inj (sourceP768L28388S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0165.rowP768L28388S1O0 p w inside
  · subst k
    have same : P768L28388S2O0.box = b := Option.some.inj (sourceP768L28388S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0165.rowP768L28388S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0165
