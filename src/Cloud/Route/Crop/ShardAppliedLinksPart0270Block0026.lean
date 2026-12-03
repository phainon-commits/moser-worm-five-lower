import Cloud.Route.Crop.AppliedLinksPart0270Block0026
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0026
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,8279,1,0),P270L8279S1O0.box),((270,8282,0,0),P270L8282S0O0.box),((270,8282,1,0),P270L8282S1O0.box),((270,8283,0,0),P270L8283S0O0.box),((270,8288,0,0),P270L8288S0O0.box),((270,8289,1,0),P270L8289S1O0.box),((270,8290,0,0),P270L8290S0O0.box),((270,8308,0,0),P270L8308S0O0.box),((270,8308,1,0),P270L8308S1O0.box),((270,8308,2,0),P270L8308S2O0.box),((270,8308,13,0),P270L8308S13O0.box),((270,8308,15,0),P270L8308S15O0.box),((270,8309,0,0),P270L8309S0O0.box),((270,8309,1,0),P270L8309S1O0.box),((270,8317,0,0),P270L8317S0O0.box),((270,8326,9,0),P270L8326S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L8279S1O0 : source (270,8279,1,0) = some P270L8279S1O0.box := by decide +kernel
theorem sourceP270L8282S0O0 : source (270,8282,0,0) = some P270L8282S0O0.box := by decide +kernel
theorem sourceP270L8282S1O0 : source (270,8282,1,0) = some P270L8282S1O0.box := by decide +kernel
theorem sourceP270L8283S0O0 : source (270,8283,0,0) = some P270L8283S0O0.box := by decide +kernel
theorem sourceP270L8288S0O0 : source (270,8288,0,0) = some P270L8288S0O0.box := by decide +kernel
theorem sourceP270L8289S1O0 : source (270,8289,1,0) = some P270L8289S1O0.box := by decide +kernel
theorem sourceP270L8290S0O0 : source (270,8290,0,0) = some P270L8290S0O0.box := by decide +kernel
theorem sourceP270L8308S0O0 : source (270,8308,0,0) = some P270L8308S0O0.box := by decide +kernel
theorem sourceP270L8308S1O0 : source (270,8308,1,0) = some P270L8308S1O0.box := by decide +kernel
theorem sourceP270L8308S2O0 : source (270,8308,2,0) = some P270L8308S2O0.box := by decide +kernel
theorem sourceP270L8308S13O0 : source (270,8308,13,0) = some P270L8308S13O0.box := by decide +kernel
theorem sourceP270L8308S15O0 : source (270,8308,15,0) = some P270L8308S15O0.box := by decide +kernel
theorem sourceP270L8309S0O0 : source (270,8309,0,0) = some P270L8309S0O0.box := by decide +kernel
theorem sourceP270L8309S1O0 : source (270,8309,1,0) = some P270L8309S1O0.box := by decide +kernel
theorem sourceP270L8317S0O0 : source (270,8317,0,0) = some P270L8317S0O0.box := by decide +kernel
theorem sourceP270L8326S9O0 : source (270,8326,9,0) = some P270L8326S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,8279,1,0) ∨ k = (270,8282,0,0) ∨ k = (270,8282,1,0) ∨ k = (270,8283,0,0) ∨ k = (270,8288,0,0) ∨ k = (270,8289,1,0) ∨ k = (270,8290,0,0) ∨ k = (270,8308,0,0) ∨ k = (270,8308,1,0) ∨ k = (270,8308,2,0) ∨ k = (270,8308,13,0) ∨ k = (270,8308,15,0) ∨ k = (270,8309,0,0) ∨ k = (270,8309,1,0) ∨ k = (270,8317,0,0) ∨ k = (270,8326,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L8279S1O0.box = b := Option.some.inj (sourceP270L8279S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0026.rowP270L8279S1O0 p w inside
  · subst k
    have same : P270L8282S0O0.box = b := Option.some.inj (sourceP270L8282S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0026.rowP270L8282S0O0 p w inside
  · subst k
    have same : P270L8282S1O0.box = b := Option.some.inj (sourceP270L8282S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0026.rowP270L8282S1O0 p w inside
  · subst k
    have same : P270L8283S0O0.box = b := Option.some.inj (sourceP270L8283S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0026.rowP270L8283S0O0 p w inside
  · subst k
    have same : P270L8288S0O0.box = b := Option.some.inj (sourceP270L8288S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0026.rowP270L8288S0O0 p w inside
  · subst k
    have same : P270L8289S1O0.box = b := Option.some.inj (sourceP270L8289S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0026.rowP270L8289S1O0 p w inside
  · subst k
    have same : P270L8290S0O0.box = b := Option.some.inj (sourceP270L8290S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0026.rowP270L8290S0O0 p w inside
  · subst k
    have same : P270L8308S0O0.box = b := Option.some.inj (sourceP270L8308S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0026.rowP270L8308S0O0 p w inside
  · subst k
    have same : P270L8308S1O0.box = b := Option.some.inj (sourceP270L8308S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0026.rowP270L8308S1O0 p w inside
  · subst k
    have same : P270L8308S2O0.box = b := Option.some.inj (sourceP270L8308S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0026.rowP270L8308S2O0 p w inside
  · subst k
    have same : P270L8308S13O0.box = b := Option.some.inj (sourceP270L8308S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0026.rowP270L8308S13O0 p w inside
  · subst k
    have same : P270L8308S15O0.box = b := Option.some.inj (sourceP270L8308S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0026.rowP270L8308S15O0 p w inside
  · subst k
    have same : P270L8309S0O0.box = b := Option.some.inj (sourceP270L8309S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0026.rowP270L8309S0O0 p w inside
  · subst k
    have same : P270L8309S1O0.box = b := Option.some.inj (sourceP270L8309S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0026.rowP270L8309S1O0 p w inside
  · subst k
    have same : P270L8317S0O0.box = b := Option.some.inj (sourceP270L8317S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0026.rowP270L8317S0O0 p w inside
  · subst k
    have same : P270L8326S9O0.box = b := Option.some.inj (sourceP270L8326S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0026.rowP270L8326S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0026
