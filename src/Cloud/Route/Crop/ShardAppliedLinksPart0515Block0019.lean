import Cloud.Route.Crop.AppliedLinksPart0515Block0019
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0019
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((515,2326,7,0),P515L2326S7O0.box),((515,2341,4,0),P515L2341S4O0.box),((515,2341,5,0),P515L2341S5O0.box),((515,2376,0,0),P515L2376S0O0.box),((515,2376,1,0),P515L2376S1O0.box),((515,2541,1,0),P515L2541S1O0.box),((515,2542,1,0),P515L2542S1O0.box),((515,2542,2,0),P515L2542S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP515L2326S7O0 : source (515,2326,7,0) = some P515L2326S7O0.box := by decide +kernel
theorem sourceP515L2341S4O0 : source (515,2341,4,0) = some P515L2341S4O0.box := by decide +kernel
theorem sourceP515L2341S5O0 : source (515,2341,5,0) = some P515L2341S5O0.box := by decide +kernel
theorem sourceP515L2376S0O0 : source (515,2376,0,0) = some P515L2376S0O0.box := by decide +kernel
theorem sourceP515L2376S1O0 : source (515,2376,1,0) = some P515L2376S1O0.box := by decide +kernel
theorem sourceP515L2541S1O0 : source (515,2541,1,0) = some P515L2541S1O0.box := by decide +kernel
theorem sourceP515L2542S1O0 : source (515,2542,1,0) = some P515L2542S1O0.box := by decide +kernel
theorem sourceP515L2542S2O0 : source (515,2542,2,0) = some P515L2542S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (515,2326,7,0) ∨ k = (515,2341,4,0) ∨ k = (515,2341,5,0) ∨ k = (515,2376,0,0) ∨ k = (515,2376,1,0) ∨ k = (515,2541,1,0) ∨ k = (515,2542,1,0) ∨ k = (515,2542,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0515.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · subst k
    have same : P515L2326S7O0.box = b := Option.some.inj (sourceP515L2326S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0019.rowP515L2326S7O0 p w inside
  · subst k
    have same : P515L2341S4O0.box = b := Option.some.inj (sourceP515L2341S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0019.rowP515L2341S4O0 p w inside
  · subst k
    have same : P515L2341S5O0.box = b := Option.some.inj (sourceP515L2341S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0019.rowP515L2341S5O0 p w inside
  · subst k
    have same : P515L2376S0O0.box = b := Option.some.inj (sourceP515L2376S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0019.rowP515L2376S0O0 p w inside
  · subst k
    have same : P515L2376S1O0.box = b := Option.some.inj (sourceP515L2376S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0019.rowP515L2376S1O0 p w inside
  · subst k
    have same : P515L2541S1O0.box = b := Option.some.inj (sourceP515L2541S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0019.rowP515L2541S1O0 p w inside
  · subst k
    have same : P515L2542S1O0.box = b := Option.some.inj (sourceP515L2542S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0019.rowP515L2542S1O0 p w inside
  · subst k
    have same : P515L2542S2O0.box = b := Option.some.inj (sourceP515L2542S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0019.rowP515L2542S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0019
