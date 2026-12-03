import Cloud.Route.Crop.AppliedLinksPart0880Block0014
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,11766,14,0),P880L11766S14O0.box),((880,11776,0,0),P880L11776S0O0.box),((880,11777,19,0),P880L11777S19O0.box),((880,11777,20,0),P880L11777S20O0.box),((880,11781,0,0),P880L11781S0O0.box),((880,11781,5,0),P880L11781S5O0.box),((880,11781,6,0),P880L11781S6O0.box),((880,11786,0,0),P880L11786S0O0.box),((880,11786,1,0),P880L11786S1O0.box),((880,11786,2,0),P880L11786S2O0.box),((880,11786,3,0),P880L11786S3O0.box),((880,11786,4,0),P880L11786S4O0.box),((880,11791,17,0),P880L11791S17O0.box),((880,11791,18,0),P880L11791S18O0.box),((880,11791,19,0),P880L11791S19O0.box),((880,11791,20,0),P880L11791S20O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L11766S14O0 : source (880,11766,14,0) = some P880L11766S14O0.box := by decide +kernel
theorem sourceP880L11776S0O0 : source (880,11776,0,0) = some P880L11776S0O0.box := by decide +kernel
theorem sourceP880L11777S19O0 : source (880,11777,19,0) = some P880L11777S19O0.box := by decide +kernel
theorem sourceP880L11777S20O0 : source (880,11777,20,0) = some P880L11777S20O0.box := by decide +kernel
theorem sourceP880L11781S0O0 : source (880,11781,0,0) = some P880L11781S0O0.box := by decide +kernel
theorem sourceP880L11781S5O0 : source (880,11781,5,0) = some P880L11781S5O0.box := by decide +kernel
theorem sourceP880L11781S6O0 : source (880,11781,6,0) = some P880L11781S6O0.box := by decide +kernel
theorem sourceP880L11786S0O0 : source (880,11786,0,0) = some P880L11786S0O0.box := by decide +kernel
theorem sourceP880L11786S1O0 : source (880,11786,1,0) = some P880L11786S1O0.box := by decide +kernel
theorem sourceP880L11786S2O0 : source (880,11786,2,0) = some P880L11786S2O0.box := by decide +kernel
theorem sourceP880L11786S3O0 : source (880,11786,3,0) = some P880L11786S3O0.box := by decide +kernel
theorem sourceP880L11786S4O0 : source (880,11786,4,0) = some P880L11786S4O0.box := by decide +kernel
theorem sourceP880L11791S17O0 : source (880,11791,17,0) = some P880L11791S17O0.box := by decide +kernel
theorem sourceP880L11791S18O0 : source (880,11791,18,0) = some P880L11791S18O0.box := by decide +kernel
theorem sourceP880L11791S19O0 : source (880,11791,19,0) = some P880L11791S19O0.box := by decide +kernel
theorem sourceP880L11791S20O0 : source (880,11791,20,0) = some P880L11791S20O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,11766,14,0) ∨ k = (880,11776,0,0) ∨ k = (880,11777,19,0) ∨ k = (880,11777,20,0) ∨ k = (880,11781,0,0) ∨ k = (880,11781,5,0) ∨ k = (880,11781,6,0) ∨ k = (880,11786,0,0) ∨ k = (880,11786,1,0) ∨ k = (880,11786,2,0) ∨ k = (880,11786,3,0) ∨ k = (880,11786,4,0) ∨ k = (880,11791,17,0) ∨ k = (880,11791,18,0) ∨ k = (880,11791,19,0) ∨ k = (880,11791,20,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L11766S14O0.box = b := Option.some.inj (sourceP880L11766S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0014.rowP880L11766S14O0 p w inside
  · subst k
    have same : P880L11776S0O0.box = b := Option.some.inj (sourceP880L11776S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0014.rowP880L11776S0O0 p w inside
  · subst k
    have same : P880L11777S19O0.box = b := Option.some.inj (sourceP880L11777S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0014.rowP880L11777S19O0 p w inside
  · subst k
    have same : P880L11777S20O0.box = b := Option.some.inj (sourceP880L11777S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0014.rowP880L11777S20O0 p w inside
  · subst k
    have same : P880L11781S0O0.box = b := Option.some.inj (sourceP880L11781S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0014.rowP880L11781S0O0 p w inside
  · subst k
    have same : P880L11781S5O0.box = b := Option.some.inj (sourceP880L11781S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0014.rowP880L11781S5O0 p w inside
  · subst k
    have same : P880L11781S6O0.box = b := Option.some.inj (sourceP880L11781S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0014.rowP880L11781S6O0 p w inside
  · subst k
    have same : P880L11786S0O0.box = b := Option.some.inj (sourceP880L11786S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0014.rowP880L11786S0O0 p w inside
  · subst k
    have same : P880L11786S1O0.box = b := Option.some.inj (sourceP880L11786S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0014.rowP880L11786S1O0 p w inside
  · subst k
    have same : P880L11786S2O0.box = b := Option.some.inj (sourceP880L11786S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0014.rowP880L11786S2O0 p w inside
  · subst k
    have same : P880L11786S3O0.box = b := Option.some.inj (sourceP880L11786S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0014.rowP880L11786S3O0 p w inside
  · subst k
    have same : P880L11786S4O0.box = b := Option.some.inj (sourceP880L11786S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0014.rowP880L11786S4O0 p w inside
  · subst k
    have same : P880L11791S17O0.box = b := Option.some.inj (sourceP880L11791S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0014.rowP880L11791S17O0 p w inside
  · subst k
    have same : P880L11791S18O0.box = b := Option.some.inj (sourceP880L11791S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0014.rowP880L11791S18O0 p w inside
  · subst k
    have same : P880L11791S19O0.box = b := Option.some.inj (sourceP880L11791S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0014.rowP880L11791S19O0 p w inside
  · subst k
    have same : P880L11791S20O0.box = b := Option.some.inj (sourceP880L11791S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0014.rowP880L11791S20O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0014
