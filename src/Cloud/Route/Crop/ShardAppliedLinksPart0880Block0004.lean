import Cloud.Route.Crop.AppliedLinksPart0880Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,6974,0,0),P880L6974S0O0.box),((880,7069,0,0),P880L7069S0O0.box),((880,7069,1,0),P880L7069S1O0.box),((880,7071,1,0),P880L7071S1O0.box),((880,7306,7,0),P880L7306S7O0.box),((880,7306,8,0),P880L7306S8O0.box),((880,7306,9,0),P880L7306S9O0.box),((880,7307,0,0),P880L7307S0O0.box),((880,7472,1,0),P880L7472S1O0.box),((880,7938,0,0),P880L7938S0O0.box),((880,7938,1,0),P880L7938S1O0.box),((880,7938,2,0),P880L7938S2O0.box),((880,9493,2,0),P880L9493S2O0.box),((880,9525,1,0),P880L9525S1O0.box),((880,9534,1,0),P880L9534S1O0.box),((880,9574,15,0),P880L9574S15O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L6974S0O0 : source (880,6974,0,0) = some P880L6974S0O0.box := by decide +kernel
theorem sourceP880L7069S0O0 : source (880,7069,0,0) = some P880L7069S0O0.box := by decide +kernel
theorem sourceP880L7069S1O0 : source (880,7069,1,0) = some P880L7069S1O0.box := by decide +kernel
theorem sourceP880L7071S1O0 : source (880,7071,1,0) = some P880L7071S1O0.box := by decide +kernel
theorem sourceP880L7306S7O0 : source (880,7306,7,0) = some P880L7306S7O0.box := by decide +kernel
theorem sourceP880L7306S8O0 : source (880,7306,8,0) = some P880L7306S8O0.box := by decide +kernel
theorem sourceP880L7306S9O0 : source (880,7306,9,0) = some P880L7306S9O0.box := by decide +kernel
theorem sourceP880L7307S0O0 : source (880,7307,0,0) = some P880L7307S0O0.box := by decide +kernel
theorem sourceP880L7472S1O0 : source (880,7472,1,0) = some P880L7472S1O0.box := by decide +kernel
theorem sourceP880L7938S0O0 : source (880,7938,0,0) = some P880L7938S0O0.box := by decide +kernel
theorem sourceP880L7938S1O0 : source (880,7938,1,0) = some P880L7938S1O0.box := by decide +kernel
theorem sourceP880L7938S2O0 : source (880,7938,2,0) = some P880L7938S2O0.box := by decide +kernel
theorem sourceP880L9493S2O0 : source (880,9493,2,0) = some P880L9493S2O0.box := by decide +kernel
theorem sourceP880L9525S1O0 : source (880,9525,1,0) = some P880L9525S1O0.box := by decide +kernel
theorem sourceP880L9534S1O0 : source (880,9534,1,0) = some P880L9534S1O0.box := by decide +kernel
theorem sourceP880L9574S15O0 : source (880,9574,15,0) = some P880L9574S15O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,6974,0,0) ∨ k = (880,7069,0,0) ∨ k = (880,7069,1,0) ∨ k = (880,7071,1,0) ∨ k = (880,7306,7,0) ∨ k = (880,7306,8,0) ∨ k = (880,7306,9,0) ∨ k = (880,7307,0,0) ∨ k = (880,7472,1,0) ∨ k = (880,7938,0,0) ∨ k = (880,7938,1,0) ∨ k = (880,7938,2,0) ∨ k = (880,9493,2,0) ∨ k = (880,9525,1,0) ∨ k = (880,9534,1,0) ∨ k = (880,9574,15,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L6974S0O0.box = b := Option.some.inj (sourceP880L6974S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0004.rowP880L6974S0O0 p w inside
  · subst k
    have same : P880L7069S0O0.box = b := Option.some.inj (sourceP880L7069S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0004.rowP880L7069S0O0 p w inside
  · subst k
    have same : P880L7069S1O0.box = b := Option.some.inj (sourceP880L7069S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0004.rowP880L7069S1O0 p w inside
  · subst k
    have same : P880L7071S1O0.box = b := Option.some.inj (sourceP880L7071S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0004.rowP880L7071S1O0 p w inside
  · subst k
    have same : P880L7306S7O0.box = b := Option.some.inj (sourceP880L7306S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0004.rowP880L7306S7O0 p w inside
  · subst k
    have same : P880L7306S8O0.box = b := Option.some.inj (sourceP880L7306S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0004.rowP880L7306S8O0 p w inside
  · subst k
    have same : P880L7306S9O0.box = b := Option.some.inj (sourceP880L7306S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0004.rowP880L7306S9O0 p w inside
  · subst k
    have same : P880L7307S0O0.box = b := Option.some.inj (sourceP880L7307S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0004.rowP880L7307S0O0 p w inside
  · subst k
    have same : P880L7472S1O0.box = b := Option.some.inj (sourceP880L7472S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0004.rowP880L7472S1O0 p w inside
  · subst k
    have same : P880L7938S0O0.box = b := Option.some.inj (sourceP880L7938S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0004.rowP880L7938S0O0 p w inside
  · subst k
    have same : P880L7938S1O0.box = b := Option.some.inj (sourceP880L7938S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0004.rowP880L7938S1O0 p w inside
  · subst k
    have same : P880L7938S2O0.box = b := Option.some.inj (sourceP880L7938S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0004.rowP880L7938S2O0 p w inside
  · subst k
    have same : P880L9493S2O0.box = b := Option.some.inj (sourceP880L9493S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0004.rowP880L9493S2O0 p w inside
  · subst k
    have same : P880L9525S1O0.box = b := Option.some.inj (sourceP880L9525S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0004.rowP880L9525S1O0 p w inside
  · subst k
    have same : P880L9534S1O0.box = b := Option.some.inj (sourceP880L9534S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0004.rowP880L9534S1O0 p w inside
  · subst k
    have same : P880L9574S15O0.box = b := Option.some.inj (sourceP880L9574S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0004.rowP880L9574S15O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0004
