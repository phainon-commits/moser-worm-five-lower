import Cloud.Route.Crop.AppliedLinksPart0671Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0671Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((671,430,19,0),P671L430S19O0.box),((671,430,20,0),P671L430S20O0.box),((671,430,21,0),P671L430S21O0.box),((671,430,22,0),P671L430S22O0.box),((671,430,24,0),P671L430S24O0.box),((671,430,25,0),P671L430S25O0.box),((671,441,0,0),P671L441S0O0.box),((671,441,1,0),P671L441S1O0.box),((671,441,2,0),P671L441S2O0.box),((671,454,0,0),P671L454S0O0.box),((671,454,1,0),P671L454S1O0.box),((671,454,2,0),P671L454S2O0.box),((671,454,3,0),P671L454S3O0.box),((671,454,4,0),P671L454S4O0.box),((671,454,5,0),P671L454S5O0.box),((671,459,0,0),P671L459S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP671L430S19O0 : source (671,430,19,0) = some P671L430S19O0.box := by decide +kernel
theorem sourceP671L430S20O0 : source (671,430,20,0) = some P671L430S20O0.box := by decide +kernel
theorem sourceP671L430S21O0 : source (671,430,21,0) = some P671L430S21O0.box := by decide +kernel
theorem sourceP671L430S22O0 : source (671,430,22,0) = some P671L430S22O0.box := by decide +kernel
theorem sourceP671L430S24O0 : source (671,430,24,0) = some P671L430S24O0.box := by decide +kernel
theorem sourceP671L430S25O0 : source (671,430,25,0) = some P671L430S25O0.box := by decide +kernel
theorem sourceP671L441S0O0 : source (671,441,0,0) = some P671L441S0O0.box := by decide +kernel
theorem sourceP671L441S1O0 : source (671,441,1,0) = some P671L441S1O0.box := by decide +kernel
theorem sourceP671L441S2O0 : source (671,441,2,0) = some P671L441S2O0.box := by decide +kernel
theorem sourceP671L454S0O0 : source (671,454,0,0) = some P671L454S0O0.box := by decide +kernel
theorem sourceP671L454S1O0 : source (671,454,1,0) = some P671L454S1O0.box := by decide +kernel
theorem sourceP671L454S2O0 : source (671,454,2,0) = some P671L454S2O0.box := by decide +kernel
theorem sourceP671L454S3O0 : source (671,454,3,0) = some P671L454S3O0.box := by decide +kernel
theorem sourceP671L454S4O0 : source (671,454,4,0) = some P671L454S4O0.box := by decide +kernel
theorem sourceP671L454S5O0 : source (671,454,5,0) = some P671L454S5O0.box := by decide +kernel
theorem sourceP671L459S0O0 : source (671,459,0,0) = some P671L459S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (671,430,19,0) ∨ k = (671,430,20,0) ∨ k = (671,430,21,0) ∨ k = (671,430,22,0) ∨ k = (671,430,24,0) ∨ k = (671,430,25,0) ∨ k = (671,441,0,0) ∨ k = (671,441,1,0) ∨ k = (671,441,2,0) ∨ k = (671,454,0,0) ∨ k = (671,454,1,0) ∨ k = (671,454,2,0) ∨ k = (671,454,3,0) ∨ k = (671,454,4,0) ∨ k = (671,454,5,0) ∨ k = (671,459,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0671.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P671L430S19O0.box = b := Option.some.inj (sourceP671L430S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0002.rowP671L430S19O0 p w inside
  · subst k
    have same : P671L430S20O0.box = b := Option.some.inj (sourceP671L430S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0002.rowP671L430S20O0 p w inside
  · subst k
    have same : P671L430S21O0.box = b := Option.some.inj (sourceP671L430S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0002.rowP671L430S21O0 p w inside
  · subst k
    have same : P671L430S22O0.box = b := Option.some.inj (sourceP671L430S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0002.rowP671L430S22O0 p w inside
  · subst k
    have same : P671L430S24O0.box = b := Option.some.inj (sourceP671L430S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0002.rowP671L430S24O0 p w inside
  · subst k
    have same : P671L430S25O0.box = b := Option.some.inj (sourceP671L430S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0002.rowP671L430S25O0 p w inside
  · subst k
    have same : P671L441S0O0.box = b := Option.some.inj (sourceP671L441S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0002.rowP671L441S0O0 p w inside
  · subst k
    have same : P671L441S1O0.box = b := Option.some.inj (sourceP671L441S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0002.rowP671L441S1O0 p w inside
  · subst k
    have same : P671L441S2O0.box = b := Option.some.inj (sourceP671L441S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0002.rowP671L441S2O0 p w inside
  · subst k
    have same : P671L454S0O0.box = b := Option.some.inj (sourceP671L454S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0002.rowP671L454S0O0 p w inside
  · subst k
    have same : P671L454S1O0.box = b := Option.some.inj (sourceP671L454S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0002.rowP671L454S1O0 p w inside
  · subst k
    have same : P671L454S2O0.box = b := Option.some.inj (sourceP671L454S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0002.rowP671L454S2O0 p w inside
  · subst k
    have same : P671L454S3O0.box = b := Option.some.inj (sourceP671L454S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0002.rowP671L454S3O0 p w inside
  · subst k
    have same : P671L454S4O0.box = b := Option.some.inj (sourceP671L454S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0002.rowP671L454S4O0 p w inside
  · subst k
    have same : P671L454S5O0.box = b := Option.some.inj (sourceP671L454S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0002.rowP671L454S5O0 p w inside
  · subst k
    have same : P671L459S0O0.box = b := Option.some.inj (sourceP671L459S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0002.rowP671L459S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0671Block0002
