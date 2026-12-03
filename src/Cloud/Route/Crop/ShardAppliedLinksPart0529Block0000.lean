import Cloud.Route.Crop.AppliedLinksPart0529Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0529Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((529,198,0,0),P529L198S0O0.box),((529,198,1,0),P529L198S1O0.box),((529,226,0,0),P529L226S0O0.box),((529,247,8,0),P529L247S8O0.box),((529,262,5,0),P529L262S5O0.box),((529,273,0,0),P529L273S0O0.box),((529,273,5,0),P529L273S5O0.box),((529,631,0,0),P529L631S0O0.box),((529,670,2,0),P529L670S2O0.box),((529,741,2,0),P529L741S2O0.box),((529,741,5,0),P529L741S5O0.box),((529,750,1,0),P529L750S1O0.box),((529,788,3,0),P529L788S3O0.box),((529,964,2,0),P529L964S2O0.box),((529,967,1,0),P529L967S1O0.box),((529,1271,10,0),P529L1271S10O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP529L198S0O0 : source (529,198,0,0) = some P529L198S0O0.box := by decide +kernel
theorem sourceP529L198S1O0 : source (529,198,1,0) = some P529L198S1O0.box := by decide +kernel
theorem sourceP529L226S0O0 : source (529,226,0,0) = some P529L226S0O0.box := by decide +kernel
theorem sourceP529L247S8O0 : source (529,247,8,0) = some P529L247S8O0.box := by decide +kernel
theorem sourceP529L262S5O0 : source (529,262,5,0) = some P529L262S5O0.box := by decide +kernel
theorem sourceP529L273S0O0 : source (529,273,0,0) = some P529L273S0O0.box := by decide +kernel
theorem sourceP529L273S5O0 : source (529,273,5,0) = some P529L273S5O0.box := by decide +kernel
theorem sourceP529L631S0O0 : source (529,631,0,0) = some P529L631S0O0.box := by decide +kernel
theorem sourceP529L670S2O0 : source (529,670,2,0) = some P529L670S2O0.box := by decide +kernel
theorem sourceP529L741S2O0 : source (529,741,2,0) = some P529L741S2O0.box := by decide +kernel
theorem sourceP529L741S5O0 : source (529,741,5,0) = some P529L741S5O0.box := by decide +kernel
theorem sourceP529L750S1O0 : source (529,750,1,0) = some P529L750S1O0.box := by decide +kernel
theorem sourceP529L788S3O0 : source (529,788,3,0) = some P529L788S3O0.box := by decide +kernel
theorem sourceP529L964S2O0 : source (529,964,2,0) = some P529L964S2O0.box := by decide +kernel
theorem sourceP529L967S1O0 : source (529,967,1,0) = some P529L967S1O0.box := by decide +kernel
theorem sourceP529L1271S10O0 : source (529,1271,10,0) = some P529L1271S10O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (529,198,0,0) ∨ k = (529,198,1,0) ∨ k = (529,226,0,0) ∨ k = (529,247,8,0) ∨ k = (529,262,5,0) ∨ k = (529,273,0,0) ∨ k = (529,273,5,0) ∨ k = (529,631,0,0) ∨ k = (529,670,2,0) ∨ k = (529,741,2,0) ∨ k = (529,741,5,0) ∨ k = (529,750,1,0) ∨ k = (529,788,3,0) ∨ k = (529,964,2,0) ∨ k = (529,967,1,0) ∨ k = (529,1271,10,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0529.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P529L198S0O0.box = b := Option.some.inj (sourceP529L198S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0529Block0000.rowP529L198S0O0 p w inside
  · subst k
    have same : P529L198S1O0.box = b := Option.some.inj (sourceP529L198S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0529Block0000.rowP529L198S1O0 p w inside
  · subst k
    have same : P529L226S0O0.box = b := Option.some.inj (sourceP529L226S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0529Block0000.rowP529L226S0O0 p w inside
  · subst k
    have same : P529L247S8O0.box = b := Option.some.inj (sourceP529L247S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0529Block0000.rowP529L247S8O0 p w inside
  · subst k
    have same : P529L262S5O0.box = b := Option.some.inj (sourceP529L262S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0529Block0000.rowP529L262S5O0 p w inside
  · subst k
    have same : P529L273S0O0.box = b := Option.some.inj (sourceP529L273S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0529Block0000.rowP529L273S0O0 p w inside
  · subst k
    have same : P529L273S5O0.box = b := Option.some.inj (sourceP529L273S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0529Block0000.rowP529L273S5O0 p w inside
  · subst k
    have same : P529L631S0O0.box = b := Option.some.inj (sourceP529L631S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0529Block0000.rowP529L631S0O0 p w inside
  · subst k
    have same : P529L670S2O0.box = b := Option.some.inj (sourceP529L670S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0529Block0000.rowP529L670S2O0 p w inside
  · subst k
    have same : P529L741S2O0.box = b := Option.some.inj (sourceP529L741S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0529Block0000.rowP529L741S2O0 p w inside
  · subst k
    have same : P529L741S5O0.box = b := Option.some.inj (sourceP529L741S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0529Block0000.rowP529L741S5O0 p w inside
  · subst k
    have same : P529L750S1O0.box = b := Option.some.inj (sourceP529L750S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0529Block0000.rowP529L750S1O0 p w inside
  · subst k
    have same : P529L788S3O0.box = b := Option.some.inj (sourceP529L788S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0529Block0000.rowP529L788S3O0 p w inside
  · subst k
    have same : P529L964S2O0.box = b := Option.some.inj (sourceP529L964S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0529Block0000.rowP529L964S2O0 p w inside
  · subst k
    have same : P529L967S1O0.box = b := Option.some.inj (sourceP529L967S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0529Block0000.rowP529L967S1O0 p w inside
  · subst k
    have same : P529L1271S10O0.box = b := Option.some.inj (sourceP529L1271S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0529Block0000.rowP529L1271S10O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0529Block0000
