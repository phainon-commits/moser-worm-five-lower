import Cloud.Route.Crop.AppliedLinksPart0270Block0068
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0068
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,21906,12,0),P270L21906S12O0.box),((270,21906,16,0),P270L21906S16O0.box),((270,21906,17,0),P270L21906S17O0.box),((270,21906,18,0),P270L21906S18O0.box),((270,21906,19,0),P270L21906S19O0.box),((270,21915,3,0),P270L21915S3O0.box),((270,21915,6,0),P270L21915S6O0.box),((270,21915,7,0),P270L21915S7O0.box),((270,21969,6,0),P270L21969S6O0.box),((270,21971,3,0),P270L21971S3O0.box),((270,21971,4,0),P270L21971S4O0.box),((270,22231,1,0),P270L22231S1O0.box),((270,22318,0,0),P270L22318S0O0.box),((270,22325,1,0),P270L22325S1O0.box),((270,22727,0,0),P270L22727S0O0.box),((270,23964,6,0),P270L23964S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L21906S12O0 : source (270,21906,12,0) = some P270L21906S12O0.box := by decide +kernel
theorem sourceP270L21906S16O0 : source (270,21906,16,0) = some P270L21906S16O0.box := by decide +kernel
theorem sourceP270L21906S17O0 : source (270,21906,17,0) = some P270L21906S17O0.box := by decide +kernel
theorem sourceP270L21906S18O0 : source (270,21906,18,0) = some P270L21906S18O0.box := by decide +kernel
theorem sourceP270L21906S19O0 : source (270,21906,19,0) = some P270L21906S19O0.box := by decide +kernel
theorem sourceP270L21915S3O0 : source (270,21915,3,0) = some P270L21915S3O0.box := by decide +kernel
theorem sourceP270L21915S6O0 : source (270,21915,6,0) = some P270L21915S6O0.box := by decide +kernel
theorem sourceP270L21915S7O0 : source (270,21915,7,0) = some P270L21915S7O0.box := by decide +kernel
theorem sourceP270L21969S6O0 : source (270,21969,6,0) = some P270L21969S6O0.box := by decide +kernel
theorem sourceP270L21971S3O0 : source (270,21971,3,0) = some P270L21971S3O0.box := by decide +kernel
theorem sourceP270L21971S4O0 : source (270,21971,4,0) = some P270L21971S4O0.box := by decide +kernel
theorem sourceP270L22231S1O0 : source (270,22231,1,0) = some P270L22231S1O0.box := by decide +kernel
theorem sourceP270L22318S0O0 : source (270,22318,0,0) = some P270L22318S0O0.box := by decide +kernel
theorem sourceP270L22325S1O0 : source (270,22325,1,0) = some P270L22325S1O0.box := by decide +kernel
theorem sourceP270L22727S0O0 : source (270,22727,0,0) = some P270L22727S0O0.box := by decide +kernel
theorem sourceP270L23964S6O0 : source (270,23964,6,0) = some P270L23964S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,21906,12,0) ∨ k = (270,21906,16,0) ∨ k = (270,21906,17,0) ∨ k = (270,21906,18,0) ∨ k = (270,21906,19,0) ∨ k = (270,21915,3,0) ∨ k = (270,21915,6,0) ∨ k = (270,21915,7,0) ∨ k = (270,21969,6,0) ∨ k = (270,21971,3,0) ∨ k = (270,21971,4,0) ∨ k = (270,22231,1,0) ∨ k = (270,22318,0,0) ∨ k = (270,22325,1,0) ∨ k = (270,22727,0,0) ∨ k = (270,23964,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L21906S12O0.box = b := Option.some.inj (sourceP270L21906S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0068.rowP270L21906S12O0 p w inside
  · subst k
    have same : P270L21906S16O0.box = b := Option.some.inj (sourceP270L21906S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0068.rowP270L21906S16O0 p w inside
  · subst k
    have same : P270L21906S17O0.box = b := Option.some.inj (sourceP270L21906S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0068.rowP270L21906S17O0 p w inside
  · subst k
    have same : P270L21906S18O0.box = b := Option.some.inj (sourceP270L21906S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0068.rowP270L21906S18O0 p w inside
  · subst k
    have same : P270L21906S19O0.box = b := Option.some.inj (sourceP270L21906S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0068.rowP270L21906S19O0 p w inside
  · subst k
    have same : P270L21915S3O0.box = b := Option.some.inj (sourceP270L21915S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0068.rowP270L21915S3O0 p w inside
  · subst k
    have same : P270L21915S6O0.box = b := Option.some.inj (sourceP270L21915S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0068.rowP270L21915S6O0 p w inside
  · subst k
    have same : P270L21915S7O0.box = b := Option.some.inj (sourceP270L21915S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0068.rowP270L21915S7O0 p w inside
  · subst k
    have same : P270L21969S6O0.box = b := Option.some.inj (sourceP270L21969S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0068.rowP270L21969S6O0 p w inside
  · subst k
    have same : P270L21971S3O0.box = b := Option.some.inj (sourceP270L21971S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0068.rowP270L21971S3O0 p w inside
  · subst k
    have same : P270L21971S4O0.box = b := Option.some.inj (sourceP270L21971S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0068.rowP270L21971S4O0 p w inside
  · subst k
    have same : P270L22231S1O0.box = b := Option.some.inj (sourceP270L22231S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0068.rowP270L22231S1O0 p w inside
  · subst k
    have same : P270L22318S0O0.box = b := Option.some.inj (sourceP270L22318S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0068.rowP270L22318S0O0 p w inside
  · subst k
    have same : P270L22325S1O0.box = b := Option.some.inj (sourceP270L22325S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0068.rowP270L22325S1O0 p w inside
  · subst k
    have same : P270L22727S0O0.box = b := Option.some.inj (sourceP270L22727S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0068.rowP270L22727S0O0 p w inside
  · subst k
    have same : P270L23964S6O0.box = b := Option.some.inj (sourceP270L23964S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0068.rowP270L23964S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0068
