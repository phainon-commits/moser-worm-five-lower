import Cloud.Route.Crop.AppliedLinksPart0880Block0030
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0030
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,14188,3,0),P880L14188S3O0.box),((880,14188,5,0),P880L14188S5O0.box),((880,14188,7,0),P880L14188S7O0.box),((880,14188,8,0),P880L14188S8O0.box),((880,14188,10,0),P880L14188S10O0.box),((880,14188,11,0),P880L14188S11O0.box),((880,14188,12,0),P880L14188S12O0.box),((880,14188,14,0),P880L14188S14O0.box),((880,14253,0,0),P880L14253S0O0.box),((880,14253,1,0),P880L14253S1O0.box),((880,14319,0,0),P880L14319S0O0.box),((880,14319,1,0),P880L14319S1O0.box),((880,15078,0,0),P880L15078S0O0.box),((880,15606,0,0),P880L15606S0O0.box),((880,15606,2,0),P880L15606S2O0.box),((880,15661,0,0),P880L15661S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L14188S3O0 : source (880,14188,3,0) = some P880L14188S3O0.box := by decide +kernel
theorem sourceP880L14188S5O0 : source (880,14188,5,0) = some P880L14188S5O0.box := by decide +kernel
theorem sourceP880L14188S7O0 : source (880,14188,7,0) = some P880L14188S7O0.box := by decide +kernel
theorem sourceP880L14188S8O0 : source (880,14188,8,0) = some P880L14188S8O0.box := by decide +kernel
theorem sourceP880L14188S10O0 : source (880,14188,10,0) = some P880L14188S10O0.box := by decide +kernel
theorem sourceP880L14188S11O0 : source (880,14188,11,0) = some P880L14188S11O0.box := by decide +kernel
theorem sourceP880L14188S12O0 : source (880,14188,12,0) = some P880L14188S12O0.box := by decide +kernel
theorem sourceP880L14188S14O0 : source (880,14188,14,0) = some P880L14188S14O0.box := by decide +kernel
theorem sourceP880L14253S0O0 : source (880,14253,0,0) = some P880L14253S0O0.box := by decide +kernel
theorem sourceP880L14253S1O0 : source (880,14253,1,0) = some P880L14253S1O0.box := by decide +kernel
theorem sourceP880L14319S0O0 : source (880,14319,0,0) = some P880L14319S0O0.box := by decide +kernel
theorem sourceP880L14319S1O0 : source (880,14319,1,0) = some P880L14319S1O0.box := by decide +kernel
theorem sourceP880L15078S0O0 : source (880,15078,0,0) = some P880L15078S0O0.box := by decide +kernel
theorem sourceP880L15606S0O0 : source (880,15606,0,0) = some P880L15606S0O0.box := by decide +kernel
theorem sourceP880L15606S2O0 : source (880,15606,2,0) = some P880L15606S2O0.box := by decide +kernel
theorem sourceP880L15661S0O0 : source (880,15661,0,0) = some P880L15661S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,14188,3,0) ∨ k = (880,14188,5,0) ∨ k = (880,14188,7,0) ∨ k = (880,14188,8,0) ∨ k = (880,14188,10,0) ∨ k = (880,14188,11,0) ∨ k = (880,14188,12,0) ∨ k = (880,14188,14,0) ∨ k = (880,14253,0,0) ∨ k = (880,14253,1,0) ∨ k = (880,14319,0,0) ∨ k = (880,14319,1,0) ∨ k = (880,15078,0,0) ∨ k = (880,15606,0,0) ∨ k = (880,15606,2,0) ∨ k = (880,15661,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L14188S3O0.box = b := Option.some.inj (sourceP880L14188S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0030.rowP880L14188S3O0 p w inside
  · subst k
    have same : P880L14188S5O0.box = b := Option.some.inj (sourceP880L14188S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0030.rowP880L14188S5O0 p w inside
  · subst k
    have same : P880L14188S7O0.box = b := Option.some.inj (sourceP880L14188S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0030.rowP880L14188S7O0 p w inside
  · subst k
    have same : P880L14188S8O0.box = b := Option.some.inj (sourceP880L14188S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0030.rowP880L14188S8O0 p w inside
  · subst k
    have same : P880L14188S10O0.box = b := Option.some.inj (sourceP880L14188S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0030.rowP880L14188S10O0 p w inside
  · subst k
    have same : P880L14188S11O0.box = b := Option.some.inj (sourceP880L14188S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0030.rowP880L14188S11O0 p w inside
  · subst k
    have same : P880L14188S12O0.box = b := Option.some.inj (sourceP880L14188S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0030.rowP880L14188S12O0 p w inside
  · subst k
    have same : P880L14188S14O0.box = b := Option.some.inj (sourceP880L14188S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0030.rowP880L14188S14O0 p w inside
  · subst k
    have same : P880L14253S0O0.box = b := Option.some.inj (sourceP880L14253S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0030.rowP880L14253S0O0 p w inside
  · subst k
    have same : P880L14253S1O0.box = b := Option.some.inj (sourceP880L14253S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0030.rowP880L14253S1O0 p w inside
  · subst k
    have same : P880L14319S0O0.box = b := Option.some.inj (sourceP880L14319S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0030.rowP880L14319S0O0 p w inside
  · subst k
    have same : P880L14319S1O0.box = b := Option.some.inj (sourceP880L14319S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0030.rowP880L14319S1O0 p w inside
  · subst k
    have same : P880L15078S0O0.box = b := Option.some.inj (sourceP880L15078S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0030.rowP880L15078S0O0 p w inside
  · subst k
    have same : P880L15606S0O0.box = b := Option.some.inj (sourceP880L15606S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0030.rowP880L15606S0O0 p w inside
  · subst k
    have same : P880L15606S2O0.box = b := Option.some.inj (sourceP880L15606S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0030.rowP880L15606S2O0 p w inside
  · subst k
    have same : P880L15661S0O0.box = b := Option.some.inj (sourceP880L15661S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0030.rowP880L15661S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0030
