import Cloud.Route.Crop.AppliedLinksPart0880Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,60,0,0),P880L60S0O0.box),((880,63,0,0),P880L63S0O0.box),((880,63,1,0),P880L63S1O0.box),((880,63,2,0),P880L63S2O0.box),((880,63,3,0),P880L63S3O0.box),((880,63,4,0),P880L63S4O0.box),((880,63,5,0),P880L63S5O0.box),((880,64,0,0),P880L64S0O0.box),((880,64,1,0),P880L64S1O0.box),((880,64,2,0),P880L64S2O0.box),((880,64,3,0),P880L64S3O0.box),((880,64,4,0),P880L64S4O0.box),((880,64,5,0),P880L64S5O0.box),((880,64,6,0),P880L64S6O0.box),((880,126,1,0),P880L126S1O0.box),((880,126,2,0),P880L126S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L60S0O0 : source (880,60,0,0) = some P880L60S0O0.box := by decide +kernel
theorem sourceP880L63S0O0 : source (880,63,0,0) = some P880L63S0O0.box := by decide +kernel
theorem sourceP880L63S1O0 : source (880,63,1,0) = some P880L63S1O0.box := by decide +kernel
theorem sourceP880L63S2O0 : source (880,63,2,0) = some P880L63S2O0.box := by decide +kernel
theorem sourceP880L63S3O0 : source (880,63,3,0) = some P880L63S3O0.box := by decide +kernel
theorem sourceP880L63S4O0 : source (880,63,4,0) = some P880L63S4O0.box := by decide +kernel
theorem sourceP880L63S5O0 : source (880,63,5,0) = some P880L63S5O0.box := by decide +kernel
theorem sourceP880L64S0O0 : source (880,64,0,0) = some P880L64S0O0.box := by decide +kernel
theorem sourceP880L64S1O0 : source (880,64,1,0) = some P880L64S1O0.box := by decide +kernel
theorem sourceP880L64S2O0 : source (880,64,2,0) = some P880L64S2O0.box := by decide +kernel
theorem sourceP880L64S3O0 : source (880,64,3,0) = some P880L64S3O0.box := by decide +kernel
theorem sourceP880L64S4O0 : source (880,64,4,0) = some P880L64S4O0.box := by decide +kernel
theorem sourceP880L64S5O0 : source (880,64,5,0) = some P880L64S5O0.box := by decide +kernel
theorem sourceP880L64S6O0 : source (880,64,6,0) = some P880L64S6O0.box := by decide +kernel
theorem sourceP880L126S1O0 : source (880,126,1,0) = some P880L126S1O0.box := by decide +kernel
theorem sourceP880L126S2O0 : source (880,126,2,0) = some P880L126S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,60,0,0) ∨ k = (880,63,0,0) ∨ k = (880,63,1,0) ∨ k = (880,63,2,0) ∨ k = (880,63,3,0) ∨ k = (880,63,4,0) ∨ k = (880,63,5,0) ∨ k = (880,64,0,0) ∨ k = (880,64,1,0) ∨ k = (880,64,2,0) ∨ k = (880,64,3,0) ∨ k = (880,64,4,0) ∨ k = (880,64,5,0) ∨ k = (880,64,6,0) ∨ k = (880,126,1,0) ∨ k = (880,126,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L60S0O0.box = b := Option.some.inj (sourceP880L60S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0000.rowP880L60S0O0 p w inside
  · subst k
    have same : P880L63S0O0.box = b := Option.some.inj (sourceP880L63S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0000.rowP880L63S0O0 p w inside
  · subst k
    have same : P880L63S1O0.box = b := Option.some.inj (sourceP880L63S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0000.rowP880L63S1O0 p w inside
  · subst k
    have same : P880L63S2O0.box = b := Option.some.inj (sourceP880L63S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0000.rowP880L63S2O0 p w inside
  · subst k
    have same : P880L63S3O0.box = b := Option.some.inj (sourceP880L63S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0000.rowP880L63S3O0 p w inside
  · subst k
    have same : P880L63S4O0.box = b := Option.some.inj (sourceP880L63S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0000.rowP880L63S4O0 p w inside
  · subst k
    have same : P880L63S5O0.box = b := Option.some.inj (sourceP880L63S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0000.rowP880L63S5O0 p w inside
  · subst k
    have same : P880L64S0O0.box = b := Option.some.inj (sourceP880L64S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0000.rowP880L64S0O0 p w inside
  · subst k
    have same : P880L64S1O0.box = b := Option.some.inj (sourceP880L64S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0000.rowP880L64S1O0 p w inside
  · subst k
    have same : P880L64S2O0.box = b := Option.some.inj (sourceP880L64S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0000.rowP880L64S2O0 p w inside
  · subst k
    have same : P880L64S3O0.box = b := Option.some.inj (sourceP880L64S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0000.rowP880L64S3O0 p w inside
  · subst k
    have same : P880L64S4O0.box = b := Option.some.inj (sourceP880L64S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0000.rowP880L64S4O0 p w inside
  · subst k
    have same : P880L64S5O0.box = b := Option.some.inj (sourceP880L64S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0000.rowP880L64S5O0 p w inside
  · subst k
    have same : P880L64S6O0.box = b := Option.some.inj (sourceP880L64S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0000.rowP880L64S6O0 p w inside
  · subst k
    have same : P880L126S1O0.box = b := Option.some.inj (sourceP880L126S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0000.rowP880L126S1O0 p w inside
  · subst k
    have same : P880L126S2O0.box = b := Option.some.inj (sourceP880L126S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0000.rowP880L126S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0000
