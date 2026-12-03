import Cloud.Route.Crop.AppliedLinksPart0880Block0016
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0016
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,11833,0,0),P880L11833S0O0.box),((880,11833,1,0),P880L11833S1O0.box),((880,11842,0,0),P880L11842S0O0.box),((880,11842,1,0),P880L11842S1O0.box),((880,11842,2,0),P880L11842S2O0.box),((880,11842,3,0),P880L11842S3O0.box),((880,11842,4,0),P880L11842S4O0.box),((880,11846,0,0),P880L11846S0O0.box),((880,11846,2,0),P880L11846S2O0.box),((880,11846,4,0),P880L11846S4O0.box),((880,11847,0,0),P880L11847S0O0.box),((880,11854,0,0),P880L11854S0O0.box),((880,11881,1,0),P880L11881S1O0.box),((880,11881,7,0),P880L11881S7O0.box),((880,11881,8,0),P880L11881S8O0.box),((880,11881,9,0),P880L11881S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L11833S0O0 : source (880,11833,0,0) = some P880L11833S0O0.box := by decide +kernel
theorem sourceP880L11833S1O0 : source (880,11833,1,0) = some P880L11833S1O0.box := by decide +kernel
theorem sourceP880L11842S0O0 : source (880,11842,0,0) = some P880L11842S0O0.box := by decide +kernel
theorem sourceP880L11842S1O0 : source (880,11842,1,0) = some P880L11842S1O0.box := by decide +kernel
theorem sourceP880L11842S2O0 : source (880,11842,2,0) = some P880L11842S2O0.box := by decide +kernel
theorem sourceP880L11842S3O0 : source (880,11842,3,0) = some P880L11842S3O0.box := by decide +kernel
theorem sourceP880L11842S4O0 : source (880,11842,4,0) = some P880L11842S4O0.box := by decide +kernel
theorem sourceP880L11846S0O0 : source (880,11846,0,0) = some P880L11846S0O0.box := by decide +kernel
theorem sourceP880L11846S2O0 : source (880,11846,2,0) = some P880L11846S2O0.box := by decide +kernel
theorem sourceP880L11846S4O0 : source (880,11846,4,0) = some P880L11846S4O0.box := by decide +kernel
theorem sourceP880L11847S0O0 : source (880,11847,0,0) = some P880L11847S0O0.box := by decide +kernel
theorem sourceP880L11854S0O0 : source (880,11854,0,0) = some P880L11854S0O0.box := by decide +kernel
theorem sourceP880L11881S1O0 : source (880,11881,1,0) = some P880L11881S1O0.box := by decide +kernel
theorem sourceP880L11881S7O0 : source (880,11881,7,0) = some P880L11881S7O0.box := by decide +kernel
theorem sourceP880L11881S8O0 : source (880,11881,8,0) = some P880L11881S8O0.box := by decide +kernel
theorem sourceP880L11881S9O0 : source (880,11881,9,0) = some P880L11881S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,11833,0,0) ∨ k = (880,11833,1,0) ∨ k = (880,11842,0,0) ∨ k = (880,11842,1,0) ∨ k = (880,11842,2,0) ∨ k = (880,11842,3,0) ∨ k = (880,11842,4,0) ∨ k = (880,11846,0,0) ∨ k = (880,11846,2,0) ∨ k = (880,11846,4,0) ∨ k = (880,11847,0,0) ∨ k = (880,11854,0,0) ∨ k = (880,11881,1,0) ∨ k = (880,11881,7,0) ∨ k = (880,11881,8,0) ∨ k = (880,11881,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L11833S0O0.box = b := Option.some.inj (sourceP880L11833S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0016.rowP880L11833S0O0 p w inside
  · subst k
    have same : P880L11833S1O0.box = b := Option.some.inj (sourceP880L11833S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0016.rowP880L11833S1O0 p w inside
  · subst k
    have same : P880L11842S0O0.box = b := Option.some.inj (sourceP880L11842S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0016.rowP880L11842S0O0 p w inside
  · subst k
    have same : P880L11842S1O0.box = b := Option.some.inj (sourceP880L11842S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0016.rowP880L11842S1O0 p w inside
  · subst k
    have same : P880L11842S2O0.box = b := Option.some.inj (sourceP880L11842S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0016.rowP880L11842S2O0 p w inside
  · subst k
    have same : P880L11842S3O0.box = b := Option.some.inj (sourceP880L11842S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0016.rowP880L11842S3O0 p w inside
  · subst k
    have same : P880L11842S4O0.box = b := Option.some.inj (sourceP880L11842S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0016.rowP880L11842S4O0 p w inside
  · subst k
    have same : P880L11846S0O0.box = b := Option.some.inj (sourceP880L11846S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0016.rowP880L11846S0O0 p w inside
  · subst k
    have same : P880L11846S2O0.box = b := Option.some.inj (sourceP880L11846S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0016.rowP880L11846S2O0 p w inside
  · subst k
    have same : P880L11846S4O0.box = b := Option.some.inj (sourceP880L11846S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0016.rowP880L11846S4O0 p w inside
  · subst k
    have same : P880L11847S0O0.box = b := Option.some.inj (sourceP880L11847S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0016.rowP880L11847S0O0 p w inside
  · subst k
    have same : P880L11854S0O0.box = b := Option.some.inj (sourceP880L11854S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0016.rowP880L11854S0O0 p w inside
  · subst k
    have same : P880L11881S1O0.box = b := Option.some.inj (sourceP880L11881S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0016.rowP880L11881S1O0 p w inside
  · subst k
    have same : P880L11881S7O0.box = b := Option.some.inj (sourceP880L11881S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0016.rowP880L11881S7O0 p w inside
  · subst k
    have same : P880L11881S8O0.box = b := Option.some.inj (sourceP880L11881S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0016.rowP880L11881S8O0 p w inside
  · subst k
    have same : P880L11881S9O0.box = b := Option.some.inj (sourceP880L11881S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0016.rowP880L11881S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0016
