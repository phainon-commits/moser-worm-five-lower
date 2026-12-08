import Cloud.Route.Crop.AppliedLinksPart0270Block0061
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0061
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,17947,16,0),P270L17947S16O0.box),((270,17947,17,0),P270L17947S17O0.box),((270,17947,18,0),P270L17947S18O0.box),((270,17947,19,0),P270L17947S19O0.box),((270,17947,20,0),P270L17947S20O0.box),((270,17972,3,0),P270L17972S3O0.box),((270,18033,0,0),P270L18033S0O0.box),((270,18033,2,0),P270L18033S2O0.box),((270,18033,4,0),P270L18033S4O0.box),((270,18033,6,0),P270L18033S6O0.box),((270,18037,2,0),P270L18037S2O0.box),((270,18037,4,0),P270L18037S4O0.box),((270,18042,0,0),P270L18042S0O0.box),((270,18042,2,0),P270L18042S2O0.box),((270,18042,4,0),P270L18042S4O0.box),((270,18042,6,0),P270L18042S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L17947S16O0 : source (270,17947,16,0) = some P270L17947S16O0.box := by decide +kernel
theorem sourceP270L17947S17O0 : source (270,17947,17,0) = some P270L17947S17O0.box := by decide +kernel
theorem sourceP270L17947S18O0 : source (270,17947,18,0) = some P270L17947S18O0.box := by decide +kernel
theorem sourceP270L17947S19O0 : source (270,17947,19,0) = some P270L17947S19O0.box := by decide +kernel
theorem sourceP270L17947S20O0 : source (270,17947,20,0) = some P270L17947S20O0.box := by decide +kernel
theorem sourceP270L17972S3O0 : source (270,17972,3,0) = some P270L17972S3O0.box := by decide +kernel
theorem sourceP270L18033S0O0 : source (270,18033,0,0) = some P270L18033S0O0.box := by decide +kernel
theorem sourceP270L18033S2O0 : source (270,18033,2,0) = some P270L18033S2O0.box := by decide +kernel
theorem sourceP270L18033S4O0 : source (270,18033,4,0) = some P270L18033S4O0.box := by decide +kernel
theorem sourceP270L18033S6O0 : source (270,18033,6,0) = some P270L18033S6O0.box := by decide +kernel
theorem sourceP270L18037S2O0 : source (270,18037,2,0) = some P270L18037S2O0.box := by decide +kernel
theorem sourceP270L18037S4O0 : source (270,18037,4,0) = some P270L18037S4O0.box := by decide +kernel
theorem sourceP270L18042S0O0 : source (270,18042,0,0) = some P270L18042S0O0.box := by decide +kernel
theorem sourceP270L18042S2O0 : source (270,18042,2,0) = some P270L18042S2O0.box := by decide +kernel
theorem sourceP270L18042S4O0 : source (270,18042,4,0) = some P270L18042S4O0.box := by decide +kernel
theorem sourceP270L18042S6O0 : source (270,18042,6,0) = some P270L18042S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,17947,16,0) ∨ k = (270,17947,17,0) ∨ k = (270,17947,18,0) ∨ k = (270,17947,19,0) ∨ k = (270,17947,20,0) ∨ k = (270,17972,3,0) ∨ k = (270,18033,0,0) ∨ k = (270,18033,2,0) ∨ k = (270,18033,4,0) ∨ k = (270,18033,6,0) ∨ k = (270,18037,2,0) ∨ k = (270,18037,4,0) ∨ k = (270,18042,0,0) ∨ k = (270,18042,2,0) ∨ k = (270,18042,4,0) ∨ k = (270,18042,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L17947S16O0.box = b := Option.some.inj (sourceP270L17947S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0061.rowP270L17947S16O0 p w inside
  · subst k
    have same : P270L17947S17O0.box = b := Option.some.inj (sourceP270L17947S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0061.rowP270L17947S17O0 p w inside
  · subst k
    have same : P270L17947S18O0.box = b := Option.some.inj (sourceP270L17947S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0061.rowP270L17947S18O0 p w inside
  · subst k
    have same : P270L17947S19O0.box = b := Option.some.inj (sourceP270L17947S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0061.rowP270L17947S19O0 p w inside
  · subst k
    have same : P270L17947S20O0.box = b := Option.some.inj (sourceP270L17947S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0061.rowP270L17947S20O0 p w inside
  · subst k
    have same : P270L17972S3O0.box = b := Option.some.inj (sourceP270L17972S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0061.rowP270L17972S3O0 p w inside
  · subst k
    have same : P270L18033S0O0.box = b := Option.some.inj (sourceP270L18033S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0061.rowP270L18033S0O0 p w inside
  · subst k
    have same : P270L18033S2O0.box = b := Option.some.inj (sourceP270L18033S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0061.rowP270L18033S2O0 p w inside
  · subst k
    have same : P270L18033S4O0.box = b := Option.some.inj (sourceP270L18033S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0061.rowP270L18033S4O0 p w inside
  · subst k
    have same : P270L18033S6O0.box = b := Option.some.inj (sourceP270L18033S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0061.rowP270L18033S6O0 p w inside
  · subst k
    have same : P270L18037S2O0.box = b := Option.some.inj (sourceP270L18037S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0061.rowP270L18037S2O0 p w inside
  · subst k
    have same : P270L18037S4O0.box = b := Option.some.inj (sourceP270L18037S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0061.rowP270L18037S4O0 p w inside
  · subst k
    have same : P270L18042S0O0.box = b := Option.some.inj (sourceP270L18042S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0061.rowP270L18042S0O0 p w inside
  · subst k
    have same : P270L18042S2O0.box = b := Option.some.inj (sourceP270L18042S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0061.rowP270L18042S2O0 p w inside
  · subst k
    have same : P270L18042S4O0.box = b := Option.some.inj (sourceP270L18042S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0061.rowP270L18042S4O0 p w inside
  · subst k
    have same : P270L18042S6O0.box = b := Option.some.inj (sourceP270L18042S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0061.rowP270L18042S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0061
