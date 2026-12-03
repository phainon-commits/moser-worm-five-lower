import Cloud.Route.Crop.AppliedLinksPart0880Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,505,2,0),P880L505S2O0.box),((880,505,3,0),P880L505S3O0.box),((880,505,4,0),P880L505S4O0.box),((880,505,5,0),P880L505S5O0.box),((880,505,14,0),P880L505S14O0.box),((880,505,15,0),P880L505S15O0.box),((880,505,16,0),P880L505S16O0.box),((880,505,17,0),P880L505S17O0.box),((880,533,0,0),P880L533S0O0.box),((880,533,1,0),P880L533S1O0.box),((880,533,2,0),P880L533S2O0.box),((880,534,0,0),P880L534S0O0.box),((880,534,1,0),P880L534S1O0.box),((880,1128,3,0),P880L1128S3O0.box),((880,1128,4,0),P880L1128S4O0.box),((880,1128,5,0),P880L1128S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L505S2O0 : source (880,505,2,0) = some P880L505S2O0.box := by decide +kernel
theorem sourceP880L505S3O0 : source (880,505,3,0) = some P880L505S3O0.box := by decide +kernel
theorem sourceP880L505S4O0 : source (880,505,4,0) = some P880L505S4O0.box := by decide +kernel
theorem sourceP880L505S5O0 : source (880,505,5,0) = some P880L505S5O0.box := by decide +kernel
theorem sourceP880L505S14O0 : source (880,505,14,0) = some P880L505S14O0.box := by decide +kernel
theorem sourceP880L505S15O0 : source (880,505,15,0) = some P880L505S15O0.box := by decide +kernel
theorem sourceP880L505S16O0 : source (880,505,16,0) = some P880L505S16O0.box := by decide +kernel
theorem sourceP880L505S17O0 : source (880,505,17,0) = some P880L505S17O0.box := by decide +kernel
theorem sourceP880L533S0O0 : source (880,533,0,0) = some P880L533S0O0.box := by decide +kernel
theorem sourceP880L533S1O0 : source (880,533,1,0) = some P880L533S1O0.box := by decide +kernel
theorem sourceP880L533S2O0 : source (880,533,2,0) = some P880L533S2O0.box := by decide +kernel
theorem sourceP880L534S0O0 : source (880,534,0,0) = some P880L534S0O0.box := by decide +kernel
theorem sourceP880L534S1O0 : source (880,534,1,0) = some P880L534S1O0.box := by decide +kernel
theorem sourceP880L1128S3O0 : source (880,1128,3,0) = some P880L1128S3O0.box := by decide +kernel
theorem sourceP880L1128S4O0 : source (880,1128,4,0) = some P880L1128S4O0.box := by decide +kernel
theorem sourceP880L1128S5O0 : source (880,1128,5,0) = some P880L1128S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,505,2,0) ∨ k = (880,505,3,0) ∨ k = (880,505,4,0) ∨ k = (880,505,5,0) ∨ k = (880,505,14,0) ∨ k = (880,505,15,0) ∨ k = (880,505,16,0) ∨ k = (880,505,17,0) ∨ k = (880,533,0,0) ∨ k = (880,533,1,0) ∨ k = (880,533,2,0) ∨ k = (880,534,0,0) ∨ k = (880,534,1,0) ∨ k = (880,1128,3,0) ∨ k = (880,1128,4,0) ∨ k = (880,1128,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L505S2O0.box = b := Option.some.inj (sourceP880L505S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0001.rowP880L505S2O0 p w inside
  · subst k
    have same : P880L505S3O0.box = b := Option.some.inj (sourceP880L505S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0001.rowP880L505S3O0 p w inside
  · subst k
    have same : P880L505S4O0.box = b := Option.some.inj (sourceP880L505S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0001.rowP880L505S4O0 p w inside
  · subst k
    have same : P880L505S5O0.box = b := Option.some.inj (sourceP880L505S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0001.rowP880L505S5O0 p w inside
  · subst k
    have same : P880L505S14O0.box = b := Option.some.inj (sourceP880L505S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0001.rowP880L505S14O0 p w inside
  · subst k
    have same : P880L505S15O0.box = b := Option.some.inj (sourceP880L505S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0001.rowP880L505S15O0 p w inside
  · subst k
    have same : P880L505S16O0.box = b := Option.some.inj (sourceP880L505S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0001.rowP880L505S16O0 p w inside
  · subst k
    have same : P880L505S17O0.box = b := Option.some.inj (sourceP880L505S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0001.rowP880L505S17O0 p w inside
  · subst k
    have same : P880L533S0O0.box = b := Option.some.inj (sourceP880L533S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0001.rowP880L533S0O0 p w inside
  · subst k
    have same : P880L533S1O0.box = b := Option.some.inj (sourceP880L533S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0001.rowP880L533S1O0 p w inside
  · subst k
    have same : P880L533S2O0.box = b := Option.some.inj (sourceP880L533S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0001.rowP880L533S2O0 p w inside
  · subst k
    have same : P880L534S0O0.box = b := Option.some.inj (sourceP880L534S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0001.rowP880L534S0O0 p w inside
  · subst k
    have same : P880L534S1O0.box = b := Option.some.inj (sourceP880L534S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0001.rowP880L534S1O0 p w inside
  · subst k
    have same : P880L1128S3O0.box = b := Option.some.inj (sourceP880L1128S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0001.rowP880L1128S3O0 p w inside
  · subst k
    have same : P880L1128S4O0.box = b := Option.some.inj (sourceP880L1128S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0001.rowP880L1128S4O0 p w inside
  · subst k
    have same : P880L1128S5O0.box = b := Option.some.inj (sourceP880L1128S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0001.rowP880L1128S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0001
