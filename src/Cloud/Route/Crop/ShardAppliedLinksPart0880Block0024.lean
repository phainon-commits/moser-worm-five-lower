import Cloud.Route.Crop.AppliedLinksPart0880Block0024
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0024
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,12686,12,0),P880L12686S12O0.box),((880,12686,39,0),P880L12686S39O0.box),((880,12688,0,0),P880L12688S0O0.box),((880,12688,1,0),P880L12688S1O0.box),((880,12692,3,0),P880L12692S3O0.box),((880,12692,4,0),P880L12692S4O0.box),((880,12692,5,0),P880L12692S5O0.box),((880,12692,6,0),P880L12692S6O0.box),((880,12692,7,0),P880L12692S7O0.box),((880,12692,8,0),P880L12692S8O0.box),((880,12692,9,0),P880L12692S9O0.box),((880,12692,10,0),P880L12692S10O0.box),((880,12692,12,0),P880L12692S12O0.box),((880,12692,13,0),P880L12692S13O0.box),((880,12692,18,0),P880L12692S18O0.box),((880,12692,19,0),P880L12692S19O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L12686S12O0 : source (880,12686,12,0) = some P880L12686S12O0.box := by decide +kernel
theorem sourceP880L12686S39O0 : source (880,12686,39,0) = some P880L12686S39O0.box := by decide +kernel
theorem sourceP880L12688S0O0 : source (880,12688,0,0) = some P880L12688S0O0.box := by decide +kernel
theorem sourceP880L12688S1O0 : source (880,12688,1,0) = some P880L12688S1O0.box := by decide +kernel
theorem sourceP880L12692S3O0 : source (880,12692,3,0) = some P880L12692S3O0.box := by decide +kernel
theorem sourceP880L12692S4O0 : source (880,12692,4,0) = some P880L12692S4O0.box := by decide +kernel
theorem sourceP880L12692S5O0 : source (880,12692,5,0) = some P880L12692S5O0.box := by decide +kernel
theorem sourceP880L12692S6O0 : source (880,12692,6,0) = some P880L12692S6O0.box := by decide +kernel
theorem sourceP880L12692S7O0 : source (880,12692,7,0) = some P880L12692S7O0.box := by decide +kernel
theorem sourceP880L12692S8O0 : source (880,12692,8,0) = some P880L12692S8O0.box := by decide +kernel
theorem sourceP880L12692S9O0 : source (880,12692,9,0) = some P880L12692S9O0.box := by decide +kernel
theorem sourceP880L12692S10O0 : source (880,12692,10,0) = some P880L12692S10O0.box := by decide +kernel
theorem sourceP880L12692S12O0 : source (880,12692,12,0) = some P880L12692S12O0.box := by decide +kernel
theorem sourceP880L12692S13O0 : source (880,12692,13,0) = some P880L12692S13O0.box := by decide +kernel
theorem sourceP880L12692S18O0 : source (880,12692,18,0) = some P880L12692S18O0.box := by decide +kernel
theorem sourceP880L12692S19O0 : source (880,12692,19,0) = some P880L12692S19O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,12686,12,0) ∨ k = (880,12686,39,0) ∨ k = (880,12688,0,0) ∨ k = (880,12688,1,0) ∨ k = (880,12692,3,0) ∨ k = (880,12692,4,0) ∨ k = (880,12692,5,0) ∨ k = (880,12692,6,0) ∨ k = (880,12692,7,0) ∨ k = (880,12692,8,0) ∨ k = (880,12692,9,0) ∨ k = (880,12692,10,0) ∨ k = (880,12692,12,0) ∨ k = (880,12692,13,0) ∨ k = (880,12692,18,0) ∨ k = (880,12692,19,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L12686S12O0.box = b := Option.some.inj (sourceP880L12686S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0024.rowP880L12686S12O0 p w inside
  · subst k
    have same : P880L12686S39O0.box = b := Option.some.inj (sourceP880L12686S39O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0024.rowP880L12686S39O0 p w inside
  · subst k
    have same : P880L12688S0O0.box = b := Option.some.inj (sourceP880L12688S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0024.rowP880L12688S0O0 p w inside
  · subst k
    have same : P880L12688S1O0.box = b := Option.some.inj (sourceP880L12688S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0024.rowP880L12688S1O0 p w inside
  · subst k
    have same : P880L12692S3O0.box = b := Option.some.inj (sourceP880L12692S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0024.rowP880L12692S3O0 p w inside
  · subst k
    have same : P880L12692S4O0.box = b := Option.some.inj (sourceP880L12692S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0024.rowP880L12692S4O0 p w inside
  · subst k
    have same : P880L12692S5O0.box = b := Option.some.inj (sourceP880L12692S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0024.rowP880L12692S5O0 p w inside
  · subst k
    have same : P880L12692S6O0.box = b := Option.some.inj (sourceP880L12692S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0024.rowP880L12692S6O0 p w inside
  · subst k
    have same : P880L12692S7O0.box = b := Option.some.inj (sourceP880L12692S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0024.rowP880L12692S7O0 p w inside
  · subst k
    have same : P880L12692S8O0.box = b := Option.some.inj (sourceP880L12692S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0024.rowP880L12692S8O0 p w inside
  · subst k
    have same : P880L12692S9O0.box = b := Option.some.inj (sourceP880L12692S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0024.rowP880L12692S9O0 p w inside
  · subst k
    have same : P880L12692S10O0.box = b := Option.some.inj (sourceP880L12692S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0024.rowP880L12692S10O0 p w inside
  · subst k
    have same : P880L12692S12O0.box = b := Option.some.inj (sourceP880L12692S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0024.rowP880L12692S12O0 p w inside
  · subst k
    have same : P880L12692S13O0.box = b := Option.some.inj (sourceP880L12692S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0024.rowP880L12692S13O0 p w inside
  · subst k
    have same : P880L12692S18O0.box = b := Option.some.inj (sourceP880L12692S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0024.rowP880L12692S18O0 p w inside
  · subst k
    have same : P880L12692S19O0.box = b := Option.some.inj (sourceP880L12692S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0024.rowP880L12692S19O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0024
