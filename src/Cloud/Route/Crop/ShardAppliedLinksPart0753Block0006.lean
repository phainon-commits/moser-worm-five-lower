import Cloud.Route.Crop.AppliedLinksPart0753Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0753Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((753,1318,0,0),P753L1318S0O0.box),((753,1318,1,0),P753L1318S1O0.box),((753,1318,2,0),P753L1318S2O0.box),((753,1318,3,0),P753L1318S3O0.box),((753,1798,0,0),P753L1798S0O0.box),((753,1798,1,0),P753L1798S1O0.box),((753,1798,2,0),P753L1798S2O0.box),((753,1798,3,0),P753L1798S3O0.box),((753,1798,4,0),P753L1798S4O0.box),((753,1798,5,0),P753L1798S5O0.box),((753,1798,6,0),P753L1798S6O0.box),((753,1860,1,0),P753L1860S1O0.box),((753,1860,3,0),P753L1860S3O0.box),((753,1860,5,0),P753L1860S5O0.box),((753,1860,6,0),P753L1860S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP753L1318S0O0 : source (753,1318,0,0) = some P753L1318S0O0.box := by decide +kernel
theorem sourceP753L1318S1O0 : source (753,1318,1,0) = some P753L1318S1O0.box := by decide +kernel
theorem sourceP753L1318S2O0 : source (753,1318,2,0) = some P753L1318S2O0.box := by decide +kernel
theorem sourceP753L1318S3O0 : source (753,1318,3,0) = some P753L1318S3O0.box := by decide +kernel
theorem sourceP753L1798S0O0 : source (753,1798,0,0) = some P753L1798S0O0.box := by decide +kernel
theorem sourceP753L1798S1O0 : source (753,1798,1,0) = some P753L1798S1O0.box := by decide +kernel
theorem sourceP753L1798S2O0 : source (753,1798,2,0) = some P753L1798S2O0.box := by decide +kernel
theorem sourceP753L1798S3O0 : source (753,1798,3,0) = some P753L1798S3O0.box := by decide +kernel
theorem sourceP753L1798S4O0 : source (753,1798,4,0) = some P753L1798S4O0.box := by decide +kernel
theorem sourceP753L1798S5O0 : source (753,1798,5,0) = some P753L1798S5O0.box := by decide +kernel
theorem sourceP753L1798S6O0 : source (753,1798,6,0) = some P753L1798S6O0.box := by decide +kernel
theorem sourceP753L1860S1O0 : source (753,1860,1,0) = some P753L1860S1O0.box := by decide +kernel
theorem sourceP753L1860S3O0 : source (753,1860,3,0) = some P753L1860S3O0.box := by decide +kernel
theorem sourceP753L1860S5O0 : source (753,1860,5,0) = some P753L1860S5O0.box := by decide +kernel
theorem sourceP753L1860S6O0 : source (753,1860,6,0) = some P753L1860S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (753,1318,0,0) ∨ k = (753,1318,1,0) ∨ k = (753,1318,2,0) ∨ k = (753,1318,3,0) ∨ k = (753,1798,0,0) ∨ k = (753,1798,1,0) ∨ k = (753,1798,2,0) ∨ k = (753,1798,3,0) ∨ k = (753,1798,4,0) ∨ k = (753,1798,5,0) ∨ k = (753,1798,6,0) ∨ k = (753,1860,1,0) ∨ k = (753,1860,3,0) ∨ k = (753,1860,5,0) ∨ k = (753,1860,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0753.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14
  · subst k
    have same : P753L1318S0O0.box = b := Option.some.inj (sourceP753L1318S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0006.rowP753L1318S0O0 p w inside
  · subst k
    have same : P753L1318S1O0.box = b := Option.some.inj (sourceP753L1318S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0006.rowP753L1318S1O0 p w inside
  · subst k
    have same : P753L1318S2O0.box = b := Option.some.inj (sourceP753L1318S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0006.rowP753L1318S2O0 p w inside
  · subst k
    have same : P753L1318S3O0.box = b := Option.some.inj (sourceP753L1318S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0006.rowP753L1318S3O0 p w inside
  · subst k
    have same : P753L1798S0O0.box = b := Option.some.inj (sourceP753L1798S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0006.rowP753L1798S0O0 p w inside
  · subst k
    have same : P753L1798S1O0.box = b := Option.some.inj (sourceP753L1798S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0006.rowP753L1798S1O0 p w inside
  · subst k
    have same : P753L1798S2O0.box = b := Option.some.inj (sourceP753L1798S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0006.rowP753L1798S2O0 p w inside
  · subst k
    have same : P753L1798S3O0.box = b := Option.some.inj (sourceP753L1798S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0006.rowP753L1798S3O0 p w inside
  · subst k
    have same : P753L1798S4O0.box = b := Option.some.inj (sourceP753L1798S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0006.rowP753L1798S4O0 p w inside
  · subst k
    have same : P753L1798S5O0.box = b := Option.some.inj (sourceP753L1798S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0006.rowP753L1798S5O0 p w inside
  · subst k
    have same : P753L1798S6O0.box = b := Option.some.inj (sourceP753L1798S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0006.rowP753L1798S6O0 p w inside
  · subst k
    have same : P753L1860S1O0.box = b := Option.some.inj (sourceP753L1860S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0006.rowP753L1860S1O0 p w inside
  · subst k
    have same : P753L1860S3O0.box = b := Option.some.inj (sourceP753L1860S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0006.rowP753L1860S3O0 p w inside
  · subst k
    have same : P753L1860S5O0.box = b := Option.some.inj (sourceP753L1860S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0006.rowP753L1860S5O0 p w inside
  · subst k
    have same : P753L1860S6O0.box = b := Option.some.inj (sourceP753L1860S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0006.rowP753L1860S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0753Block0006
