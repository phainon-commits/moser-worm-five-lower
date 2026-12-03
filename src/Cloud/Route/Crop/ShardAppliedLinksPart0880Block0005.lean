import Cloud.Route.Crop.AppliedLinksPart0880Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,9574,17,0),P880L9574S17O0.box),((880,9578,20,0),P880L9578S20O0.box),((880,9578,22,0),P880L9578S22O0.box),((880,10085,1,0),P880L10085S1O0.box),((880,10142,9,0),P880L10142S9O0.box),((880,10142,13,0),P880L10142S13O0.box),((880,10142,25,0),P880L10142S25O0.box),((880,10282,0,0),P880L10282S0O0.box),((880,10287,0,0),P880L10287S0O0.box),((880,10287,1,0),P880L10287S1O0.box),((880,10287,3,0),P880L10287S3O0.box),((880,10287,4,0),P880L10287S4O0.box),((880,10291,0,0),P880L10291S0O0.box),((880,10291,1,0),P880L10291S1O0.box),((880,10291,2,0),P880L10291S2O0.box),((880,10293,0,0),P880L10293S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L9574S17O0 : source (880,9574,17,0) = some P880L9574S17O0.box := by decide +kernel
theorem sourceP880L9578S20O0 : source (880,9578,20,0) = some P880L9578S20O0.box := by decide +kernel
theorem sourceP880L9578S22O0 : source (880,9578,22,0) = some P880L9578S22O0.box := by decide +kernel
theorem sourceP880L10085S1O0 : source (880,10085,1,0) = some P880L10085S1O0.box := by decide +kernel
theorem sourceP880L10142S9O0 : source (880,10142,9,0) = some P880L10142S9O0.box := by decide +kernel
theorem sourceP880L10142S13O0 : source (880,10142,13,0) = some P880L10142S13O0.box := by decide +kernel
theorem sourceP880L10142S25O0 : source (880,10142,25,0) = some P880L10142S25O0.box := by decide +kernel
theorem sourceP880L10282S0O0 : source (880,10282,0,0) = some P880L10282S0O0.box := by decide +kernel
theorem sourceP880L10287S0O0 : source (880,10287,0,0) = some P880L10287S0O0.box := by decide +kernel
theorem sourceP880L10287S1O0 : source (880,10287,1,0) = some P880L10287S1O0.box := by decide +kernel
theorem sourceP880L10287S3O0 : source (880,10287,3,0) = some P880L10287S3O0.box := by decide +kernel
theorem sourceP880L10287S4O0 : source (880,10287,4,0) = some P880L10287S4O0.box := by decide +kernel
theorem sourceP880L10291S0O0 : source (880,10291,0,0) = some P880L10291S0O0.box := by decide +kernel
theorem sourceP880L10291S1O0 : source (880,10291,1,0) = some P880L10291S1O0.box := by decide +kernel
theorem sourceP880L10291S2O0 : source (880,10291,2,0) = some P880L10291S2O0.box := by decide +kernel
theorem sourceP880L10293S0O0 : source (880,10293,0,0) = some P880L10293S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,9574,17,0) ∨ k = (880,9578,20,0) ∨ k = (880,9578,22,0) ∨ k = (880,10085,1,0) ∨ k = (880,10142,9,0) ∨ k = (880,10142,13,0) ∨ k = (880,10142,25,0) ∨ k = (880,10282,0,0) ∨ k = (880,10287,0,0) ∨ k = (880,10287,1,0) ∨ k = (880,10287,3,0) ∨ k = (880,10287,4,0) ∨ k = (880,10291,0,0) ∨ k = (880,10291,1,0) ∨ k = (880,10291,2,0) ∨ k = (880,10293,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L9574S17O0.box = b := Option.some.inj (sourceP880L9574S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0005.rowP880L9574S17O0 p w inside
  · subst k
    have same : P880L9578S20O0.box = b := Option.some.inj (sourceP880L9578S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0005.rowP880L9578S20O0 p w inside
  · subst k
    have same : P880L9578S22O0.box = b := Option.some.inj (sourceP880L9578S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0005.rowP880L9578S22O0 p w inside
  · subst k
    have same : P880L10085S1O0.box = b := Option.some.inj (sourceP880L10085S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0005.rowP880L10085S1O0 p w inside
  · subst k
    have same : P880L10142S9O0.box = b := Option.some.inj (sourceP880L10142S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0005.rowP880L10142S9O0 p w inside
  · subst k
    have same : P880L10142S13O0.box = b := Option.some.inj (sourceP880L10142S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0005.rowP880L10142S13O0 p w inside
  · subst k
    have same : P880L10142S25O0.box = b := Option.some.inj (sourceP880L10142S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0005.rowP880L10142S25O0 p w inside
  · subst k
    have same : P880L10282S0O0.box = b := Option.some.inj (sourceP880L10282S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0005.rowP880L10282S0O0 p w inside
  · subst k
    have same : P880L10287S0O0.box = b := Option.some.inj (sourceP880L10287S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0005.rowP880L10287S0O0 p w inside
  · subst k
    have same : P880L10287S1O0.box = b := Option.some.inj (sourceP880L10287S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0005.rowP880L10287S1O0 p w inside
  · subst k
    have same : P880L10287S3O0.box = b := Option.some.inj (sourceP880L10287S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0005.rowP880L10287S3O0 p w inside
  · subst k
    have same : P880L10287S4O0.box = b := Option.some.inj (sourceP880L10287S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0005.rowP880L10287S4O0 p w inside
  · subst k
    have same : P880L10291S0O0.box = b := Option.some.inj (sourceP880L10291S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0005.rowP880L10291S0O0 p w inside
  · subst k
    have same : P880L10291S1O0.box = b := Option.some.inj (sourceP880L10291S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0005.rowP880L10291S1O0 p w inside
  · subst k
    have same : P880L10291S2O0.box = b := Option.some.inj (sourceP880L10291S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0005.rowP880L10291S2O0 p w inside
  · subst k
    have same : P880L10293S0O0.box = b := Option.some.inj (sourceP880L10293S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0005.rowP880L10293S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0005
