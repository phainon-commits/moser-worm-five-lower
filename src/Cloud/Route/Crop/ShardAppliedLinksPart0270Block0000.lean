import Cloud.Route.Crop.AppliedLinksPart0270Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,28,0,0),P270L28S0O0.box),((270,28,1,0),P270L28S1O0.box),((270,28,2,0),P270L28S2O0.box),((270,80,0,0),P270L80S0O0.box),((270,80,1,0),P270L80S1O0.box),((270,80,3,0),P270L80S3O0.box),((270,80,4,0),P270L80S4O0.box),((270,197,0,0),P270L197S0O0.box),((270,197,1,0),P270L197S1O0.box),((270,325,0,0),P270L325S0O0.box),((270,344,0,0),P270L344S0O0.box),((270,344,1,0),P270L344S1O0.box),((270,344,2,0),P270L344S2O0.box),((270,344,4,0),P270L344S4O0.box),((270,344,5,0),P270L344S5O0.box),((270,344,6,0),P270L344S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L28S0O0 : source (270,28,0,0) = some P270L28S0O0.box := by decide +kernel
theorem sourceP270L28S1O0 : source (270,28,1,0) = some P270L28S1O0.box := by decide +kernel
theorem sourceP270L28S2O0 : source (270,28,2,0) = some P270L28S2O0.box := by decide +kernel
theorem sourceP270L80S0O0 : source (270,80,0,0) = some P270L80S0O0.box := by decide +kernel
theorem sourceP270L80S1O0 : source (270,80,1,0) = some P270L80S1O0.box := by decide +kernel
theorem sourceP270L80S3O0 : source (270,80,3,0) = some P270L80S3O0.box := by decide +kernel
theorem sourceP270L80S4O0 : source (270,80,4,0) = some P270L80S4O0.box := by decide +kernel
theorem sourceP270L197S0O0 : source (270,197,0,0) = some P270L197S0O0.box := by decide +kernel
theorem sourceP270L197S1O0 : source (270,197,1,0) = some P270L197S1O0.box := by decide +kernel
theorem sourceP270L325S0O0 : source (270,325,0,0) = some P270L325S0O0.box := by decide +kernel
theorem sourceP270L344S0O0 : source (270,344,0,0) = some P270L344S0O0.box := by decide +kernel
theorem sourceP270L344S1O0 : source (270,344,1,0) = some P270L344S1O0.box := by decide +kernel
theorem sourceP270L344S2O0 : source (270,344,2,0) = some P270L344S2O0.box := by decide +kernel
theorem sourceP270L344S4O0 : source (270,344,4,0) = some P270L344S4O0.box := by decide +kernel
theorem sourceP270L344S5O0 : source (270,344,5,0) = some P270L344S5O0.box := by decide +kernel
theorem sourceP270L344S6O0 : source (270,344,6,0) = some P270L344S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,28,0,0) ∨ k = (270,28,1,0) ∨ k = (270,28,2,0) ∨ k = (270,80,0,0) ∨ k = (270,80,1,0) ∨ k = (270,80,3,0) ∨ k = (270,80,4,0) ∨ k = (270,197,0,0) ∨ k = (270,197,1,0) ∨ k = (270,325,0,0) ∨ k = (270,344,0,0) ∨ k = (270,344,1,0) ∨ k = (270,344,2,0) ∨ k = (270,344,4,0) ∨ k = (270,344,5,0) ∨ k = (270,344,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L28S0O0.box = b := Option.some.inj (sourceP270L28S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0000.rowP270L28S0O0 p w inside
  · subst k
    have same : P270L28S1O0.box = b := Option.some.inj (sourceP270L28S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0000.rowP270L28S1O0 p w inside
  · subst k
    have same : P270L28S2O0.box = b := Option.some.inj (sourceP270L28S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0000.rowP270L28S2O0 p w inside
  · subst k
    have same : P270L80S0O0.box = b := Option.some.inj (sourceP270L80S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0000.rowP270L80S0O0 p w inside
  · subst k
    have same : P270L80S1O0.box = b := Option.some.inj (sourceP270L80S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0000.rowP270L80S1O0 p w inside
  · subst k
    have same : P270L80S3O0.box = b := Option.some.inj (sourceP270L80S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0000.rowP270L80S3O0 p w inside
  · subst k
    have same : P270L80S4O0.box = b := Option.some.inj (sourceP270L80S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0000.rowP270L80S4O0 p w inside
  · subst k
    have same : P270L197S0O0.box = b := Option.some.inj (sourceP270L197S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0000.rowP270L197S0O0 p w inside
  · subst k
    have same : P270L197S1O0.box = b := Option.some.inj (sourceP270L197S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0000.rowP270L197S1O0 p w inside
  · subst k
    have same : P270L325S0O0.box = b := Option.some.inj (sourceP270L325S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0000.rowP270L325S0O0 p w inside
  · subst k
    have same : P270L344S0O0.box = b := Option.some.inj (sourceP270L344S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0000.rowP270L344S0O0 p w inside
  · subst k
    have same : P270L344S1O0.box = b := Option.some.inj (sourceP270L344S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0000.rowP270L344S1O0 p w inside
  · subst k
    have same : P270L344S2O0.box = b := Option.some.inj (sourceP270L344S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0000.rowP270L344S2O0 p w inside
  · subst k
    have same : P270L344S4O0.box = b := Option.some.inj (sourceP270L344S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0000.rowP270L344S4O0 p w inside
  · subst k
    have same : P270L344S5O0.box = b := Option.some.inj (sourceP270L344S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0000.rowP270L344S5O0 p w inside
  · subst k
    have same : P270L344S6O0.box = b := Option.some.inj (sourceP270L344S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0000.rowP270L344S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0000
