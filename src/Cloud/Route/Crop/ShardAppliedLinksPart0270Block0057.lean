import Cloud.Route.Crop.AppliedLinksPart0270Block0057
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0057
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,17846,15,0),P270L17846S15O0.box),((270,17846,18,0),P270L17846S18O0.box),((270,17846,21,0),P270L17846S21O0.box),((270,17846,22,0),P270L17846S22O0.box),((270,17846,23,0),P270L17846S23O0.box),((270,17846,24,0),P270L17846S24O0.box),((270,17846,25,0),P270L17846S25O0.box),((270,17846,26,0),P270L17846S26O0.box),((270,17854,0,0),P270L17854S0O0.box),((270,17854,1,0),P270L17854S1O0.box),((270,17854,2,0),P270L17854S2O0.box),((270,17854,3,0),P270L17854S3O0.box),((270,17854,4,0),P270L17854S4O0.box),((270,17854,5,0),P270L17854S5O0.box),((270,17854,6,0),P270L17854S6O0.box),((270,17854,7,0),P270L17854S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L17846S15O0 : source (270,17846,15,0) = some P270L17846S15O0.box := by decide +kernel
theorem sourceP270L17846S18O0 : source (270,17846,18,0) = some P270L17846S18O0.box := by decide +kernel
theorem sourceP270L17846S21O0 : source (270,17846,21,0) = some P270L17846S21O0.box := by decide +kernel
theorem sourceP270L17846S22O0 : source (270,17846,22,0) = some P270L17846S22O0.box := by decide +kernel
theorem sourceP270L17846S23O0 : source (270,17846,23,0) = some P270L17846S23O0.box := by decide +kernel
theorem sourceP270L17846S24O0 : source (270,17846,24,0) = some P270L17846S24O0.box := by decide +kernel
theorem sourceP270L17846S25O0 : source (270,17846,25,0) = some P270L17846S25O0.box := by decide +kernel
theorem sourceP270L17846S26O0 : source (270,17846,26,0) = some P270L17846S26O0.box := by decide +kernel
theorem sourceP270L17854S0O0 : source (270,17854,0,0) = some P270L17854S0O0.box := by decide +kernel
theorem sourceP270L17854S1O0 : source (270,17854,1,0) = some P270L17854S1O0.box := by decide +kernel
theorem sourceP270L17854S2O0 : source (270,17854,2,0) = some P270L17854S2O0.box := by decide +kernel
theorem sourceP270L17854S3O0 : source (270,17854,3,0) = some P270L17854S3O0.box := by decide +kernel
theorem sourceP270L17854S4O0 : source (270,17854,4,0) = some P270L17854S4O0.box := by decide +kernel
theorem sourceP270L17854S5O0 : source (270,17854,5,0) = some P270L17854S5O0.box := by decide +kernel
theorem sourceP270L17854S6O0 : source (270,17854,6,0) = some P270L17854S6O0.box := by decide +kernel
theorem sourceP270L17854S7O0 : source (270,17854,7,0) = some P270L17854S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,17846,15,0) ∨ k = (270,17846,18,0) ∨ k = (270,17846,21,0) ∨ k = (270,17846,22,0) ∨ k = (270,17846,23,0) ∨ k = (270,17846,24,0) ∨ k = (270,17846,25,0) ∨ k = (270,17846,26,0) ∨ k = (270,17854,0,0) ∨ k = (270,17854,1,0) ∨ k = (270,17854,2,0) ∨ k = (270,17854,3,0) ∨ k = (270,17854,4,0) ∨ k = (270,17854,5,0) ∨ k = (270,17854,6,0) ∨ k = (270,17854,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L17846S15O0.box = b := Option.some.inj (sourceP270L17846S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0057.rowP270L17846S15O0 p w inside
  · subst k
    have same : P270L17846S18O0.box = b := Option.some.inj (sourceP270L17846S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0057.rowP270L17846S18O0 p w inside
  · subst k
    have same : P270L17846S21O0.box = b := Option.some.inj (sourceP270L17846S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0057.rowP270L17846S21O0 p w inside
  · subst k
    have same : P270L17846S22O0.box = b := Option.some.inj (sourceP270L17846S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0057.rowP270L17846S22O0 p w inside
  · subst k
    have same : P270L17846S23O0.box = b := Option.some.inj (sourceP270L17846S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0057.rowP270L17846S23O0 p w inside
  · subst k
    have same : P270L17846S24O0.box = b := Option.some.inj (sourceP270L17846S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0057.rowP270L17846S24O0 p w inside
  · subst k
    have same : P270L17846S25O0.box = b := Option.some.inj (sourceP270L17846S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0057.rowP270L17846S25O0 p w inside
  · subst k
    have same : P270L17846S26O0.box = b := Option.some.inj (sourceP270L17846S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0057.rowP270L17846S26O0 p w inside
  · subst k
    have same : P270L17854S0O0.box = b := Option.some.inj (sourceP270L17854S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0057.rowP270L17854S0O0 p w inside
  · subst k
    have same : P270L17854S1O0.box = b := Option.some.inj (sourceP270L17854S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0057.rowP270L17854S1O0 p w inside
  · subst k
    have same : P270L17854S2O0.box = b := Option.some.inj (sourceP270L17854S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0057.rowP270L17854S2O0 p w inside
  · subst k
    have same : P270L17854S3O0.box = b := Option.some.inj (sourceP270L17854S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0057.rowP270L17854S3O0 p w inside
  · subst k
    have same : P270L17854S4O0.box = b := Option.some.inj (sourceP270L17854S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0057.rowP270L17854S4O0 p w inside
  · subst k
    have same : P270L17854S5O0.box = b := Option.some.inj (sourceP270L17854S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0057.rowP270L17854S5O0 p w inside
  · subst k
    have same : P270L17854S6O0.box = b := Option.some.inj (sourceP270L17854S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0057.rowP270L17854S6O0 p w inside
  · subst k
    have same : P270L17854S7O0.box = b := Option.some.inj (sourceP270L17854S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0057.rowP270L17854S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0057
