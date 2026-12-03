import Cloud.Route.Crop.AppliedLinksPart0609Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0609Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((609,54,4,0),P609L54S4O0.box),((609,62,0,0),P609L62S0O0.box),((609,67,8,0),P609L67S8O0.box),((609,78,0,0),P609L78S0O0.box),((609,78,1,0),P609L78S1O0.box),((609,78,2,0),P609L78S2O0.box),((609,100,0,0),P609L100S0O0.box),((609,118,0,0),P609L118S0O0.box),((609,135,0,0),P609L135S0O0.box),((609,135,1,0),P609L135S1O0.box),((609,174,0,0),P609L174S0O0.box),((609,196,1,0),P609L196S1O0.box),((609,426,0,0),P609L426S0O0.box),((609,426,1,0),P609L426S1O0.box),((609,711,2,0),P609L711S2O0.box),((609,835,0,0),P609L835S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP609L54S4O0 : source (609,54,4,0) = some P609L54S4O0.box := by decide +kernel
theorem sourceP609L62S0O0 : source (609,62,0,0) = some P609L62S0O0.box := by decide +kernel
theorem sourceP609L67S8O0 : source (609,67,8,0) = some P609L67S8O0.box := by decide +kernel
theorem sourceP609L78S0O0 : source (609,78,0,0) = some P609L78S0O0.box := by decide +kernel
theorem sourceP609L78S1O0 : source (609,78,1,0) = some P609L78S1O0.box := by decide +kernel
theorem sourceP609L78S2O0 : source (609,78,2,0) = some P609L78S2O0.box := by decide +kernel
theorem sourceP609L100S0O0 : source (609,100,0,0) = some P609L100S0O0.box := by decide +kernel
theorem sourceP609L118S0O0 : source (609,118,0,0) = some P609L118S0O0.box := by decide +kernel
theorem sourceP609L135S0O0 : source (609,135,0,0) = some P609L135S0O0.box := by decide +kernel
theorem sourceP609L135S1O0 : source (609,135,1,0) = some P609L135S1O0.box := by decide +kernel
theorem sourceP609L174S0O0 : source (609,174,0,0) = some P609L174S0O0.box := by decide +kernel
theorem sourceP609L196S1O0 : source (609,196,1,0) = some P609L196S1O0.box := by decide +kernel
theorem sourceP609L426S0O0 : source (609,426,0,0) = some P609L426S0O0.box := by decide +kernel
theorem sourceP609L426S1O0 : source (609,426,1,0) = some P609L426S1O0.box := by decide +kernel
theorem sourceP609L711S2O0 : source (609,711,2,0) = some P609L711S2O0.box := by decide +kernel
theorem sourceP609L835S0O0 : source (609,835,0,0) = some P609L835S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (609,54,4,0) ∨ k = (609,62,0,0) ∨ k = (609,67,8,0) ∨ k = (609,78,0,0) ∨ k = (609,78,1,0) ∨ k = (609,78,2,0) ∨ k = (609,100,0,0) ∨ k = (609,118,0,0) ∨ k = (609,135,0,0) ∨ k = (609,135,1,0) ∨ k = (609,174,0,0) ∨ k = (609,196,1,0) ∨ k = (609,426,0,0) ∨ k = (609,426,1,0) ∨ k = (609,711,2,0) ∨ k = (609,835,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0609.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P609L54S4O0.box = b := Option.some.inj (sourceP609L54S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0000.rowP609L54S4O0 p w inside
  · subst k
    have same : P609L62S0O0.box = b := Option.some.inj (sourceP609L62S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0000.rowP609L62S0O0 p w inside
  · subst k
    have same : P609L67S8O0.box = b := Option.some.inj (sourceP609L67S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0000.rowP609L67S8O0 p w inside
  · subst k
    have same : P609L78S0O0.box = b := Option.some.inj (sourceP609L78S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0000.rowP609L78S0O0 p w inside
  · subst k
    have same : P609L78S1O0.box = b := Option.some.inj (sourceP609L78S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0000.rowP609L78S1O0 p w inside
  · subst k
    have same : P609L78S2O0.box = b := Option.some.inj (sourceP609L78S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0000.rowP609L78S2O0 p w inside
  · subst k
    have same : P609L100S0O0.box = b := Option.some.inj (sourceP609L100S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0000.rowP609L100S0O0 p w inside
  · subst k
    have same : P609L118S0O0.box = b := Option.some.inj (sourceP609L118S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0000.rowP609L118S0O0 p w inside
  · subst k
    have same : P609L135S0O0.box = b := Option.some.inj (sourceP609L135S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0000.rowP609L135S0O0 p w inside
  · subst k
    have same : P609L135S1O0.box = b := Option.some.inj (sourceP609L135S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0000.rowP609L135S1O0 p w inside
  · subst k
    have same : P609L174S0O0.box = b := Option.some.inj (sourceP609L174S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0000.rowP609L174S0O0 p w inside
  · subst k
    have same : P609L196S1O0.box = b := Option.some.inj (sourceP609L196S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0000.rowP609L196S1O0 p w inside
  · subst k
    have same : P609L426S0O0.box = b := Option.some.inj (sourceP609L426S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0000.rowP609L426S0O0 p w inside
  · subst k
    have same : P609L426S1O0.box = b := Option.some.inj (sourceP609L426S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0000.rowP609L426S1O0 p w inside
  · subst k
    have same : P609L711S2O0.box = b := Option.some.inj (sourceP609L711S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0000.rowP609L711S2O0 p w inside
  · subst k
    have same : P609L835S0O0.box = b := Option.some.inj (sourceP609L835S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0000.rowP609L835S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0609Block0000
