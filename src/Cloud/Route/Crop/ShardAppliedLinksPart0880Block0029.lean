import Cloud.Route.Crop.AppliedLinksPart0880Block0029
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0029
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,13806,1,0),P880L13806S1O0.box),((880,13944,1,0),P880L13944S1O0.box),((880,13944,2,0),P880L13944S2O0.box),((880,13944,3,0),P880L13944S3O0.box),((880,13944,4,0),P880L13944S4O0.box),((880,13944,5,0),P880L13944S5O0.box),((880,13958,0,0),P880L13958S0O0.box),((880,13958,1,0),P880L13958S1O0.box),((880,13958,2,0),P880L13958S2O0.box),((880,14029,0,0),P880L14029S0O0.box),((880,14029,1,0),P880L14029S1O0.box),((880,14066,0,0),P880L14066S0O0.box),((880,14066,1,0),P880L14066S1O0.box),((880,14125,0,0),P880L14125S0O0.box),((880,14188,0,0),P880L14188S0O0.box),((880,14188,1,0),P880L14188S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L13806S1O0 : source (880,13806,1,0) = some P880L13806S1O0.box := by decide +kernel
theorem sourceP880L13944S1O0 : source (880,13944,1,0) = some P880L13944S1O0.box := by decide +kernel
theorem sourceP880L13944S2O0 : source (880,13944,2,0) = some P880L13944S2O0.box := by decide +kernel
theorem sourceP880L13944S3O0 : source (880,13944,3,0) = some P880L13944S3O0.box := by decide +kernel
theorem sourceP880L13944S4O0 : source (880,13944,4,0) = some P880L13944S4O0.box := by decide +kernel
theorem sourceP880L13944S5O0 : source (880,13944,5,0) = some P880L13944S5O0.box := by decide +kernel
theorem sourceP880L13958S0O0 : source (880,13958,0,0) = some P880L13958S0O0.box := by decide +kernel
theorem sourceP880L13958S1O0 : source (880,13958,1,0) = some P880L13958S1O0.box := by decide +kernel
theorem sourceP880L13958S2O0 : source (880,13958,2,0) = some P880L13958S2O0.box := by decide +kernel
theorem sourceP880L14029S0O0 : source (880,14029,0,0) = some P880L14029S0O0.box := by decide +kernel
theorem sourceP880L14029S1O0 : source (880,14029,1,0) = some P880L14029S1O0.box := by decide +kernel
theorem sourceP880L14066S0O0 : source (880,14066,0,0) = some P880L14066S0O0.box := by decide +kernel
theorem sourceP880L14066S1O0 : source (880,14066,1,0) = some P880L14066S1O0.box := by decide +kernel
theorem sourceP880L14125S0O0 : source (880,14125,0,0) = some P880L14125S0O0.box := by decide +kernel
theorem sourceP880L14188S0O0 : source (880,14188,0,0) = some P880L14188S0O0.box := by decide +kernel
theorem sourceP880L14188S1O0 : source (880,14188,1,0) = some P880L14188S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,13806,1,0) ∨ k = (880,13944,1,0) ∨ k = (880,13944,2,0) ∨ k = (880,13944,3,0) ∨ k = (880,13944,4,0) ∨ k = (880,13944,5,0) ∨ k = (880,13958,0,0) ∨ k = (880,13958,1,0) ∨ k = (880,13958,2,0) ∨ k = (880,14029,0,0) ∨ k = (880,14029,1,0) ∨ k = (880,14066,0,0) ∨ k = (880,14066,1,0) ∨ k = (880,14125,0,0) ∨ k = (880,14188,0,0) ∨ k = (880,14188,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L13806S1O0.box = b := Option.some.inj (sourceP880L13806S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0029.rowP880L13806S1O0 p w inside
  · subst k
    have same : P880L13944S1O0.box = b := Option.some.inj (sourceP880L13944S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0029.rowP880L13944S1O0 p w inside
  · subst k
    have same : P880L13944S2O0.box = b := Option.some.inj (sourceP880L13944S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0029.rowP880L13944S2O0 p w inside
  · subst k
    have same : P880L13944S3O0.box = b := Option.some.inj (sourceP880L13944S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0029.rowP880L13944S3O0 p w inside
  · subst k
    have same : P880L13944S4O0.box = b := Option.some.inj (sourceP880L13944S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0029.rowP880L13944S4O0 p w inside
  · subst k
    have same : P880L13944S5O0.box = b := Option.some.inj (sourceP880L13944S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0029.rowP880L13944S5O0 p w inside
  · subst k
    have same : P880L13958S0O0.box = b := Option.some.inj (sourceP880L13958S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0029.rowP880L13958S0O0 p w inside
  · subst k
    have same : P880L13958S1O0.box = b := Option.some.inj (sourceP880L13958S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0029.rowP880L13958S1O0 p w inside
  · subst k
    have same : P880L13958S2O0.box = b := Option.some.inj (sourceP880L13958S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0029.rowP880L13958S2O0 p w inside
  · subst k
    have same : P880L14029S0O0.box = b := Option.some.inj (sourceP880L14029S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0029.rowP880L14029S0O0 p w inside
  · subst k
    have same : P880L14029S1O0.box = b := Option.some.inj (sourceP880L14029S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0029.rowP880L14029S1O0 p w inside
  · subst k
    have same : P880L14066S0O0.box = b := Option.some.inj (sourceP880L14066S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0029.rowP880L14066S0O0 p w inside
  · subst k
    have same : P880L14066S1O0.box = b := Option.some.inj (sourceP880L14066S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0029.rowP880L14066S1O0 p w inside
  · subst k
    have same : P880L14125S0O0.box = b := Option.some.inj (sourceP880L14125S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0029.rowP880L14125S0O0 p w inside
  · subst k
    have same : P880L14188S0O0.box = b := Option.some.inj (sourceP880L14188S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0029.rowP880L14188S0O0 p w inside
  · subst k
    have same : P880L14188S1O0.box = b := Option.some.inj (sourceP880L14188S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0029.rowP880L14188S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0029
