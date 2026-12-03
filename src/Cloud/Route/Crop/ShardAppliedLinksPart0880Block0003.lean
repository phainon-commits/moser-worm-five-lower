import Cloud.Route.Crop.AppliedLinksPart0880Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,5745,1,0),P880L5745S1O0.box),((880,5759,0,0),P880L5759S0O0.box),((880,5759,1,0),P880L5759S1O0.box),((880,5820,1,0),P880L5820S1O0.box),((880,6366,1,0),P880L6366S1O0.box),((880,6416,1,0),P880L6416S1O0.box),((880,6416,2,0),P880L6416S2O0.box),((880,6416,3,0),P880L6416S3O0.box),((880,6416,4,0),P880L6416S4O0.box),((880,6422,0,0),P880L6422S0O0.box),((880,6438,2,0),P880L6438S2O0.box),((880,6906,0,0),P880L6906S0O0.box),((880,6906,30,0),P880L6906S30O0.box),((880,6906,32,0),P880L6906S32O0.box),((880,6907,10,0),P880L6907S10O0.box),((880,6907,11,0),P880L6907S11O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L5745S1O0 : source (880,5745,1,0) = some P880L5745S1O0.box := by decide +kernel
theorem sourceP880L5759S0O0 : source (880,5759,0,0) = some P880L5759S0O0.box := by decide +kernel
theorem sourceP880L5759S1O0 : source (880,5759,1,0) = some P880L5759S1O0.box := by decide +kernel
theorem sourceP880L5820S1O0 : source (880,5820,1,0) = some P880L5820S1O0.box := by decide +kernel
theorem sourceP880L6366S1O0 : source (880,6366,1,0) = some P880L6366S1O0.box := by decide +kernel
theorem sourceP880L6416S1O0 : source (880,6416,1,0) = some P880L6416S1O0.box := by decide +kernel
theorem sourceP880L6416S2O0 : source (880,6416,2,0) = some P880L6416S2O0.box := by decide +kernel
theorem sourceP880L6416S3O0 : source (880,6416,3,0) = some P880L6416S3O0.box := by decide +kernel
theorem sourceP880L6416S4O0 : source (880,6416,4,0) = some P880L6416S4O0.box := by decide +kernel
theorem sourceP880L6422S0O0 : source (880,6422,0,0) = some P880L6422S0O0.box := by decide +kernel
theorem sourceP880L6438S2O0 : source (880,6438,2,0) = some P880L6438S2O0.box := by decide +kernel
theorem sourceP880L6906S0O0 : source (880,6906,0,0) = some P880L6906S0O0.box := by decide +kernel
theorem sourceP880L6906S30O0 : source (880,6906,30,0) = some P880L6906S30O0.box := by decide +kernel
theorem sourceP880L6906S32O0 : source (880,6906,32,0) = some P880L6906S32O0.box := by decide +kernel
theorem sourceP880L6907S10O0 : source (880,6907,10,0) = some P880L6907S10O0.box := by decide +kernel
theorem sourceP880L6907S11O0 : source (880,6907,11,0) = some P880L6907S11O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,5745,1,0) ∨ k = (880,5759,0,0) ∨ k = (880,5759,1,0) ∨ k = (880,5820,1,0) ∨ k = (880,6366,1,0) ∨ k = (880,6416,1,0) ∨ k = (880,6416,2,0) ∨ k = (880,6416,3,0) ∨ k = (880,6416,4,0) ∨ k = (880,6422,0,0) ∨ k = (880,6438,2,0) ∨ k = (880,6906,0,0) ∨ k = (880,6906,30,0) ∨ k = (880,6906,32,0) ∨ k = (880,6907,10,0) ∨ k = (880,6907,11,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L5745S1O0.box = b := Option.some.inj (sourceP880L5745S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0003.rowP880L5745S1O0 p w inside
  · subst k
    have same : P880L5759S0O0.box = b := Option.some.inj (sourceP880L5759S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0003.rowP880L5759S0O0 p w inside
  · subst k
    have same : P880L5759S1O0.box = b := Option.some.inj (sourceP880L5759S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0003.rowP880L5759S1O0 p w inside
  · subst k
    have same : P880L5820S1O0.box = b := Option.some.inj (sourceP880L5820S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0003.rowP880L5820S1O0 p w inside
  · subst k
    have same : P880L6366S1O0.box = b := Option.some.inj (sourceP880L6366S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0003.rowP880L6366S1O0 p w inside
  · subst k
    have same : P880L6416S1O0.box = b := Option.some.inj (sourceP880L6416S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0003.rowP880L6416S1O0 p w inside
  · subst k
    have same : P880L6416S2O0.box = b := Option.some.inj (sourceP880L6416S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0003.rowP880L6416S2O0 p w inside
  · subst k
    have same : P880L6416S3O0.box = b := Option.some.inj (sourceP880L6416S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0003.rowP880L6416S3O0 p w inside
  · subst k
    have same : P880L6416S4O0.box = b := Option.some.inj (sourceP880L6416S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0003.rowP880L6416S4O0 p w inside
  · subst k
    have same : P880L6422S0O0.box = b := Option.some.inj (sourceP880L6422S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0003.rowP880L6422S0O0 p w inside
  · subst k
    have same : P880L6438S2O0.box = b := Option.some.inj (sourceP880L6438S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0003.rowP880L6438S2O0 p w inside
  · subst k
    have same : P880L6906S0O0.box = b := Option.some.inj (sourceP880L6906S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0003.rowP880L6906S0O0 p w inside
  · subst k
    have same : P880L6906S30O0.box = b := Option.some.inj (sourceP880L6906S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0003.rowP880L6906S30O0 p w inside
  · subst k
    have same : P880L6906S32O0.box = b := Option.some.inj (sourceP880L6906S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0003.rowP880L6906S32O0 p w inside
  · subst k
    have same : P880L6907S10O0.box = b := Option.some.inj (sourceP880L6907S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0003.rowP880L6907S10O0 p w inside
  · subst k
    have same : P880L6907S11O0.box = b := Option.some.inj (sourceP880L6907S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0003.rowP880L6907S11O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0003
