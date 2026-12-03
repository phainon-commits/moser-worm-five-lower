import Cloud.Route.Crop.AppliedLinksPart0515Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((515,1017,1,0),P515L1017S1O0.box),((515,1018,0,0),P515L1018S0O0.box),((515,1018,1,0),P515L1018S1O0.box),((515,1018,2,0),P515L1018S2O0.box),((515,1021,1,0),P515L1021S1O0.box),((515,1021,2,0),P515L1021S2O0.box),((515,1023,3,0),P515L1023S3O0.box),((515,1023,4,0),P515L1023S4O0.box),((515,1023,5,0),P515L1023S5O0.box),((515,1023,6,0),P515L1023S6O0.box),((515,1024,2,0),P515L1024S2O0.box),((515,1033,1,0),P515L1033S1O0.box),((515,1033,4,0),P515L1033S4O0.box),((515,1033,5,0),P515L1033S5O0.box),((515,1033,7,0),P515L1033S7O0.box),((515,1033,8,0),P515L1033S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP515L1017S1O0 : source (515,1017,1,0) = some P515L1017S1O0.box := by decide +kernel
theorem sourceP515L1018S0O0 : source (515,1018,0,0) = some P515L1018S0O0.box := by decide +kernel
theorem sourceP515L1018S1O0 : source (515,1018,1,0) = some P515L1018S1O0.box := by decide +kernel
theorem sourceP515L1018S2O0 : source (515,1018,2,0) = some P515L1018S2O0.box := by decide +kernel
theorem sourceP515L1021S1O0 : source (515,1021,1,0) = some P515L1021S1O0.box := by decide +kernel
theorem sourceP515L1021S2O0 : source (515,1021,2,0) = some P515L1021S2O0.box := by decide +kernel
theorem sourceP515L1023S3O0 : source (515,1023,3,0) = some P515L1023S3O0.box := by decide +kernel
theorem sourceP515L1023S4O0 : source (515,1023,4,0) = some P515L1023S4O0.box := by decide +kernel
theorem sourceP515L1023S5O0 : source (515,1023,5,0) = some P515L1023S5O0.box := by decide +kernel
theorem sourceP515L1023S6O0 : source (515,1023,6,0) = some P515L1023S6O0.box := by decide +kernel
theorem sourceP515L1024S2O0 : source (515,1024,2,0) = some P515L1024S2O0.box := by decide +kernel
theorem sourceP515L1033S1O0 : source (515,1033,1,0) = some P515L1033S1O0.box := by decide +kernel
theorem sourceP515L1033S4O0 : source (515,1033,4,0) = some P515L1033S4O0.box := by decide +kernel
theorem sourceP515L1033S5O0 : source (515,1033,5,0) = some P515L1033S5O0.box := by decide +kernel
theorem sourceP515L1033S7O0 : source (515,1033,7,0) = some P515L1033S7O0.box := by decide +kernel
theorem sourceP515L1033S8O0 : source (515,1033,8,0) = some P515L1033S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (515,1017,1,0) ∨ k = (515,1018,0,0) ∨ k = (515,1018,1,0) ∨ k = (515,1018,2,0) ∨ k = (515,1021,1,0) ∨ k = (515,1021,2,0) ∨ k = (515,1023,3,0) ∨ k = (515,1023,4,0) ∨ k = (515,1023,5,0) ∨ k = (515,1023,6,0) ∨ k = (515,1024,2,0) ∨ k = (515,1033,1,0) ∨ k = (515,1033,4,0) ∨ k = (515,1033,5,0) ∨ k = (515,1033,7,0) ∨ k = (515,1033,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0515.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P515L1017S1O0.box = b := Option.some.inj (sourceP515L1017S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0002.rowP515L1017S1O0 p w inside
  · subst k
    have same : P515L1018S0O0.box = b := Option.some.inj (sourceP515L1018S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0002.rowP515L1018S0O0 p w inside
  · subst k
    have same : P515L1018S1O0.box = b := Option.some.inj (sourceP515L1018S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0002.rowP515L1018S1O0 p w inside
  · subst k
    have same : P515L1018S2O0.box = b := Option.some.inj (sourceP515L1018S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0002.rowP515L1018S2O0 p w inside
  · subst k
    have same : P515L1021S1O0.box = b := Option.some.inj (sourceP515L1021S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0002.rowP515L1021S1O0 p w inside
  · subst k
    have same : P515L1021S2O0.box = b := Option.some.inj (sourceP515L1021S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0002.rowP515L1021S2O0 p w inside
  · subst k
    have same : P515L1023S3O0.box = b := Option.some.inj (sourceP515L1023S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0002.rowP515L1023S3O0 p w inside
  · subst k
    have same : P515L1023S4O0.box = b := Option.some.inj (sourceP515L1023S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0002.rowP515L1023S4O0 p w inside
  · subst k
    have same : P515L1023S5O0.box = b := Option.some.inj (sourceP515L1023S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0002.rowP515L1023S5O0 p w inside
  · subst k
    have same : P515L1023S6O0.box = b := Option.some.inj (sourceP515L1023S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0002.rowP515L1023S6O0 p w inside
  · subst k
    have same : P515L1024S2O0.box = b := Option.some.inj (sourceP515L1024S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0002.rowP515L1024S2O0 p w inside
  · subst k
    have same : P515L1033S1O0.box = b := Option.some.inj (sourceP515L1033S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0002.rowP515L1033S1O0 p w inside
  · subst k
    have same : P515L1033S4O0.box = b := Option.some.inj (sourceP515L1033S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0002.rowP515L1033S4O0 p w inside
  · subst k
    have same : P515L1033S5O0.box = b := Option.some.inj (sourceP515L1033S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0002.rowP515L1033S5O0 p w inside
  · subst k
    have same : P515L1033S7O0.box = b := Option.some.inj (sourceP515L1033S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0002.rowP515L1033S7O0 p w inside
  · subst k
    have same : P515L1033S8O0.box = b := Option.some.inj (sourceP515L1033S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0002.rowP515L1033S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0002
