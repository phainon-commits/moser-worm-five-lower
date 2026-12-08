import Cloud.Route.Crop.AppliedLinksPart0880Block0028
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0028
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,13376,1,0),P880L13376S1O0.box),((880,13376,4,0),P880L13376S4O0.box),((880,13376,5,0),P880L13376S5O0.box),((880,13376,8,0),P880L13376S8O0.box),((880,13376,9,0),P880L13376S9O0.box),((880,13535,0,0),P880L13535S0O0.box),((880,13535,1,0),P880L13535S1O0.box),((880,13535,2,0),P880L13535S2O0.box),((880,13690,0,0),P880L13690S0O0.box),((880,13690,1,0),P880L13690S1O0.box),((880,13690,2,0),P880L13690S2O0.box),((880,13690,3,0),P880L13690S3O0.box),((880,13760,0,0),P880L13760S0O0.box),((880,13760,1,0),P880L13760S1O0.box),((880,13762,1,0),P880L13762S1O0.box),((880,13806,0,0),P880L13806S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L13376S1O0 : source (880,13376,1,0) = some P880L13376S1O0.box := by decide +kernel
theorem sourceP880L13376S4O0 : source (880,13376,4,0) = some P880L13376S4O0.box := by decide +kernel
theorem sourceP880L13376S5O0 : source (880,13376,5,0) = some P880L13376S5O0.box := by decide +kernel
theorem sourceP880L13376S8O0 : source (880,13376,8,0) = some P880L13376S8O0.box := by decide +kernel
theorem sourceP880L13376S9O0 : source (880,13376,9,0) = some P880L13376S9O0.box := by decide +kernel
theorem sourceP880L13535S0O0 : source (880,13535,0,0) = some P880L13535S0O0.box := by decide +kernel
theorem sourceP880L13535S1O0 : source (880,13535,1,0) = some P880L13535S1O0.box := by decide +kernel
theorem sourceP880L13535S2O0 : source (880,13535,2,0) = some P880L13535S2O0.box := by decide +kernel
theorem sourceP880L13690S0O0 : source (880,13690,0,0) = some P880L13690S0O0.box := by decide +kernel
theorem sourceP880L13690S1O0 : source (880,13690,1,0) = some P880L13690S1O0.box := by decide +kernel
theorem sourceP880L13690S2O0 : source (880,13690,2,0) = some P880L13690S2O0.box := by decide +kernel
theorem sourceP880L13690S3O0 : source (880,13690,3,0) = some P880L13690S3O0.box := by decide +kernel
theorem sourceP880L13760S0O0 : source (880,13760,0,0) = some P880L13760S0O0.box := by decide +kernel
theorem sourceP880L13760S1O0 : source (880,13760,1,0) = some P880L13760S1O0.box := by decide +kernel
theorem sourceP880L13762S1O0 : source (880,13762,1,0) = some P880L13762S1O0.box := by decide +kernel
theorem sourceP880L13806S0O0 : source (880,13806,0,0) = some P880L13806S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,13376,1,0) ∨ k = (880,13376,4,0) ∨ k = (880,13376,5,0) ∨ k = (880,13376,8,0) ∨ k = (880,13376,9,0) ∨ k = (880,13535,0,0) ∨ k = (880,13535,1,0) ∨ k = (880,13535,2,0) ∨ k = (880,13690,0,0) ∨ k = (880,13690,1,0) ∨ k = (880,13690,2,0) ∨ k = (880,13690,3,0) ∨ k = (880,13760,0,0) ∨ k = (880,13760,1,0) ∨ k = (880,13762,1,0) ∨ k = (880,13806,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L13376S1O0.box = b := Option.some.inj (sourceP880L13376S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0028.rowP880L13376S1O0 p w inside
  · subst k
    have same : P880L13376S4O0.box = b := Option.some.inj (sourceP880L13376S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0028.rowP880L13376S4O0 p w inside
  · subst k
    have same : P880L13376S5O0.box = b := Option.some.inj (sourceP880L13376S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0028.rowP880L13376S5O0 p w inside
  · subst k
    have same : P880L13376S8O0.box = b := Option.some.inj (sourceP880L13376S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0028.rowP880L13376S8O0 p w inside
  · subst k
    have same : P880L13376S9O0.box = b := Option.some.inj (sourceP880L13376S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0028.rowP880L13376S9O0 p w inside
  · subst k
    have same : P880L13535S0O0.box = b := Option.some.inj (sourceP880L13535S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0028.rowP880L13535S0O0 p w inside
  · subst k
    have same : P880L13535S1O0.box = b := Option.some.inj (sourceP880L13535S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0028.rowP880L13535S1O0 p w inside
  · subst k
    have same : P880L13535S2O0.box = b := Option.some.inj (sourceP880L13535S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0028.rowP880L13535S2O0 p w inside
  · subst k
    have same : P880L13690S0O0.box = b := Option.some.inj (sourceP880L13690S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0028.rowP880L13690S0O0 p w inside
  · subst k
    have same : P880L13690S1O0.box = b := Option.some.inj (sourceP880L13690S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0028.rowP880L13690S1O0 p w inside
  · subst k
    have same : P880L13690S2O0.box = b := Option.some.inj (sourceP880L13690S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0028.rowP880L13690S2O0 p w inside
  · subst k
    have same : P880L13690S3O0.box = b := Option.some.inj (sourceP880L13690S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0028.rowP880L13690S3O0 p w inside
  · subst k
    have same : P880L13760S0O0.box = b := Option.some.inj (sourceP880L13760S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0028.rowP880L13760S0O0 p w inside
  · subst k
    have same : P880L13760S1O0.box = b := Option.some.inj (sourceP880L13760S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0028.rowP880L13760S1O0 p w inside
  · subst k
    have same : P880L13762S1O0.box = b := Option.some.inj (sourceP880L13762S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0028.rowP880L13762S1O0 p w inside
  · subst k
    have same : P880L13806S0O0.box = b := Option.some.inj (sourceP880L13806S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0028.rowP880L13806S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0028
