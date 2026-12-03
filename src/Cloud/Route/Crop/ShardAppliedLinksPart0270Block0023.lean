import Cloud.Route.Crop.AppliedLinksPart0270Block0023
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0023
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,8112,0,0),P270L8112S0O0.box),((270,8112,16,0),P270L8112S16O0.box),((270,8112,18,0),P270L8112S18O0.box),((270,8112,19,0),P270L8112S19O0.box),((270,8121,0,0),P270L8121S0O0.box),((270,8121,3,0),P270L8121S3O0.box),((270,8122,0,0),P270L8122S0O0.box),((270,8122,1,0),P270L8122S1O0.box),((270,8122,2,0),P270L8122S2O0.box),((270,8122,4,0),P270L8122S4O0.box),((270,8123,0,0),P270L8123S0O0.box),((270,8123,1,0),P270L8123S1O0.box),((270,8132,4,0),P270L8132S4O0.box),((270,8132,8,0),P270L8132S8O0.box),((270,8133,1,0),P270L8133S1O0.box),((270,8133,5,0),P270L8133S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L8112S0O0 : source (270,8112,0,0) = some P270L8112S0O0.box := by decide +kernel
theorem sourceP270L8112S16O0 : source (270,8112,16,0) = some P270L8112S16O0.box := by decide +kernel
theorem sourceP270L8112S18O0 : source (270,8112,18,0) = some P270L8112S18O0.box := by decide +kernel
theorem sourceP270L8112S19O0 : source (270,8112,19,0) = some P270L8112S19O0.box := by decide +kernel
theorem sourceP270L8121S0O0 : source (270,8121,0,0) = some P270L8121S0O0.box := by decide +kernel
theorem sourceP270L8121S3O0 : source (270,8121,3,0) = some P270L8121S3O0.box := by decide +kernel
theorem sourceP270L8122S0O0 : source (270,8122,0,0) = some P270L8122S0O0.box := by decide +kernel
theorem sourceP270L8122S1O0 : source (270,8122,1,0) = some P270L8122S1O0.box := by decide +kernel
theorem sourceP270L8122S2O0 : source (270,8122,2,0) = some P270L8122S2O0.box := by decide +kernel
theorem sourceP270L8122S4O0 : source (270,8122,4,0) = some P270L8122S4O0.box := by decide +kernel
theorem sourceP270L8123S0O0 : source (270,8123,0,0) = some P270L8123S0O0.box := by decide +kernel
theorem sourceP270L8123S1O0 : source (270,8123,1,0) = some P270L8123S1O0.box := by decide +kernel
theorem sourceP270L8132S4O0 : source (270,8132,4,0) = some P270L8132S4O0.box := by decide +kernel
theorem sourceP270L8132S8O0 : source (270,8132,8,0) = some P270L8132S8O0.box := by decide +kernel
theorem sourceP270L8133S1O0 : source (270,8133,1,0) = some P270L8133S1O0.box := by decide +kernel
theorem sourceP270L8133S5O0 : source (270,8133,5,0) = some P270L8133S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,8112,0,0) ∨ k = (270,8112,16,0) ∨ k = (270,8112,18,0) ∨ k = (270,8112,19,0) ∨ k = (270,8121,0,0) ∨ k = (270,8121,3,0) ∨ k = (270,8122,0,0) ∨ k = (270,8122,1,0) ∨ k = (270,8122,2,0) ∨ k = (270,8122,4,0) ∨ k = (270,8123,0,0) ∨ k = (270,8123,1,0) ∨ k = (270,8132,4,0) ∨ k = (270,8132,8,0) ∨ k = (270,8133,1,0) ∨ k = (270,8133,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L8112S0O0.box = b := Option.some.inj (sourceP270L8112S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0023.rowP270L8112S0O0 p w inside
  · subst k
    have same : P270L8112S16O0.box = b := Option.some.inj (sourceP270L8112S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0023.rowP270L8112S16O0 p w inside
  · subst k
    have same : P270L8112S18O0.box = b := Option.some.inj (sourceP270L8112S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0023.rowP270L8112S18O0 p w inside
  · subst k
    have same : P270L8112S19O0.box = b := Option.some.inj (sourceP270L8112S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0023.rowP270L8112S19O0 p w inside
  · subst k
    have same : P270L8121S0O0.box = b := Option.some.inj (sourceP270L8121S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0023.rowP270L8121S0O0 p w inside
  · subst k
    have same : P270L8121S3O0.box = b := Option.some.inj (sourceP270L8121S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0023.rowP270L8121S3O0 p w inside
  · subst k
    have same : P270L8122S0O0.box = b := Option.some.inj (sourceP270L8122S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0023.rowP270L8122S0O0 p w inside
  · subst k
    have same : P270L8122S1O0.box = b := Option.some.inj (sourceP270L8122S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0023.rowP270L8122S1O0 p w inside
  · subst k
    have same : P270L8122S2O0.box = b := Option.some.inj (sourceP270L8122S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0023.rowP270L8122S2O0 p w inside
  · subst k
    have same : P270L8122S4O0.box = b := Option.some.inj (sourceP270L8122S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0023.rowP270L8122S4O0 p w inside
  · subst k
    have same : P270L8123S0O0.box = b := Option.some.inj (sourceP270L8123S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0023.rowP270L8123S0O0 p w inside
  · subst k
    have same : P270L8123S1O0.box = b := Option.some.inj (sourceP270L8123S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0023.rowP270L8123S1O0 p w inside
  · subst k
    have same : P270L8132S4O0.box = b := Option.some.inj (sourceP270L8132S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0023.rowP270L8132S4O0 p w inside
  · subst k
    have same : P270L8132S8O0.box = b := Option.some.inj (sourceP270L8132S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0023.rowP270L8132S8O0 p w inside
  · subst k
    have same : P270L8133S1O0.box = b := Option.some.inj (sourceP270L8133S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0023.rowP270L8133S1O0 p w inside
  · subst k
    have same : P270L8133S5O0.box = b := Option.some.inj (sourceP270L8133S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0023.rowP270L8133S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0023
