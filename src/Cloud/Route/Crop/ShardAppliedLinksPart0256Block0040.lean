import Cloud.Route.Crop.AppliedLinksPart0256Block0040
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0040
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,12787,0,0),P256L12787S0O0.box),((256,12787,1,0),P256L12787S1O0.box),((256,12787,2,0),P256L12787S2O0.box),((256,12787,3,0),P256L12787S3O0.box),((256,12787,4,0),P256L12787S4O0.box),((256,12793,0,0),P256L12793S0O0.box),((256,12793,2,0),P256L12793S2O0.box),((256,12793,4,0),P256L12793S4O0.box),((256,12793,6,0),P256L12793S6O0.box),((256,12793,7,0),P256L12793S7O0.box),((256,12793,9,0),P256L12793S9O0.box),((256,12793,11,0),P256L12793S11O0.box),((256,12793,12,0),P256L12793S12O0.box),((256,12793,14,0),P256L12793S14O0.box),((256,12799,0,0),P256L12799S0O0.box),((256,12799,4,0),P256L12799S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L12787S0O0 : source (256,12787,0,0) = some P256L12787S0O0.box := by decide +kernel
theorem sourceP256L12787S1O0 : source (256,12787,1,0) = some P256L12787S1O0.box := by decide +kernel
theorem sourceP256L12787S2O0 : source (256,12787,2,0) = some P256L12787S2O0.box := by decide +kernel
theorem sourceP256L12787S3O0 : source (256,12787,3,0) = some P256L12787S3O0.box := by decide +kernel
theorem sourceP256L12787S4O0 : source (256,12787,4,0) = some P256L12787S4O0.box := by decide +kernel
theorem sourceP256L12793S0O0 : source (256,12793,0,0) = some P256L12793S0O0.box := by decide +kernel
theorem sourceP256L12793S2O0 : source (256,12793,2,0) = some P256L12793S2O0.box := by decide +kernel
theorem sourceP256L12793S4O0 : source (256,12793,4,0) = some P256L12793S4O0.box := by decide +kernel
theorem sourceP256L12793S6O0 : source (256,12793,6,0) = some P256L12793S6O0.box := by decide +kernel
theorem sourceP256L12793S7O0 : source (256,12793,7,0) = some P256L12793S7O0.box := by decide +kernel
theorem sourceP256L12793S9O0 : source (256,12793,9,0) = some P256L12793S9O0.box := by decide +kernel
theorem sourceP256L12793S11O0 : source (256,12793,11,0) = some P256L12793S11O0.box := by decide +kernel
theorem sourceP256L12793S12O0 : source (256,12793,12,0) = some P256L12793S12O0.box := by decide +kernel
theorem sourceP256L12793S14O0 : source (256,12793,14,0) = some P256L12793S14O0.box := by decide +kernel
theorem sourceP256L12799S0O0 : source (256,12799,0,0) = some P256L12799S0O0.box := by decide +kernel
theorem sourceP256L12799S4O0 : source (256,12799,4,0) = some P256L12799S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,12787,0,0) ∨ k = (256,12787,1,0) ∨ k = (256,12787,2,0) ∨ k = (256,12787,3,0) ∨ k = (256,12787,4,0) ∨ k = (256,12793,0,0) ∨ k = (256,12793,2,0) ∨ k = (256,12793,4,0) ∨ k = (256,12793,6,0) ∨ k = (256,12793,7,0) ∨ k = (256,12793,9,0) ∨ k = (256,12793,11,0) ∨ k = (256,12793,12,0) ∨ k = (256,12793,14,0) ∨ k = (256,12799,0,0) ∨ k = (256,12799,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L12787S0O0.box = b := Option.some.inj (sourceP256L12787S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0040.rowP256L12787S0O0 p w inside
  · subst k
    have same : P256L12787S1O0.box = b := Option.some.inj (sourceP256L12787S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0040.rowP256L12787S1O0 p w inside
  · subst k
    have same : P256L12787S2O0.box = b := Option.some.inj (sourceP256L12787S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0040.rowP256L12787S2O0 p w inside
  · subst k
    have same : P256L12787S3O0.box = b := Option.some.inj (sourceP256L12787S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0040.rowP256L12787S3O0 p w inside
  · subst k
    have same : P256L12787S4O0.box = b := Option.some.inj (sourceP256L12787S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0040.rowP256L12787S4O0 p w inside
  · subst k
    have same : P256L12793S0O0.box = b := Option.some.inj (sourceP256L12793S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0040.rowP256L12793S0O0 p w inside
  · subst k
    have same : P256L12793S2O0.box = b := Option.some.inj (sourceP256L12793S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0040.rowP256L12793S2O0 p w inside
  · subst k
    have same : P256L12793S4O0.box = b := Option.some.inj (sourceP256L12793S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0040.rowP256L12793S4O0 p w inside
  · subst k
    have same : P256L12793S6O0.box = b := Option.some.inj (sourceP256L12793S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0040.rowP256L12793S6O0 p w inside
  · subst k
    have same : P256L12793S7O0.box = b := Option.some.inj (sourceP256L12793S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0040.rowP256L12793S7O0 p w inside
  · subst k
    have same : P256L12793S9O0.box = b := Option.some.inj (sourceP256L12793S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0040.rowP256L12793S9O0 p w inside
  · subst k
    have same : P256L12793S11O0.box = b := Option.some.inj (sourceP256L12793S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0040.rowP256L12793S11O0 p w inside
  · subst k
    have same : P256L12793S12O0.box = b := Option.some.inj (sourceP256L12793S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0040.rowP256L12793S12O0 p w inside
  · subst k
    have same : P256L12793S14O0.box = b := Option.some.inj (sourceP256L12793S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0040.rowP256L12793S14O0 p w inside
  · subst k
    have same : P256L12799S0O0.box = b := Option.some.inj (sourceP256L12799S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0040.rowP256L12799S0O0 p w inside
  · subst k
    have same : P256L12799S4O0.box = b := Option.some.inj (sourceP256L12799S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0040.rowP256L12799S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0040
