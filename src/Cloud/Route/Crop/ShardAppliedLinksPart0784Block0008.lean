import Cloud.Route.Crop.AppliedLinksPart0784Block0008
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,2233,6,0),P784L2233S6O0.box),((784,2291,0,0),P784L2291S0O0.box),((784,2291,1,0),P784L2291S1O0.box),((784,2319,0,0),P784L2319S0O0.box),((784,2319,2,0),P784L2319S2O0.box),((784,2594,0,0),P784L2594S0O0.box),((784,2594,1,0),P784L2594S1O0.box),((784,2594,2,0),P784L2594S2O0.box),((784,2855,0,0),P784L2855S0O0.box),((784,2855,1,0),P784L2855S1O0.box),((784,2855,3,0),P784L2855S3O0.box),((784,4040,0,0),P784L4040S0O0.box),((784,4142,0,0),P784L4142S0O0.box),((784,4142,1,0),P784L4142S1O0.box),((784,4142,2,0),P784L4142S2O0.box),((784,4149,0,0),P784L4149S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L2233S6O0 : source (784,2233,6,0) = some P784L2233S6O0.box := by decide +kernel
theorem sourceP784L2291S0O0 : source (784,2291,0,0) = some P784L2291S0O0.box := by decide +kernel
theorem sourceP784L2291S1O0 : source (784,2291,1,0) = some P784L2291S1O0.box := by decide +kernel
theorem sourceP784L2319S0O0 : source (784,2319,0,0) = some P784L2319S0O0.box := by decide +kernel
theorem sourceP784L2319S2O0 : source (784,2319,2,0) = some P784L2319S2O0.box := by decide +kernel
theorem sourceP784L2594S0O0 : source (784,2594,0,0) = some P784L2594S0O0.box := by decide +kernel
theorem sourceP784L2594S1O0 : source (784,2594,1,0) = some P784L2594S1O0.box := by decide +kernel
theorem sourceP784L2594S2O0 : source (784,2594,2,0) = some P784L2594S2O0.box := by decide +kernel
theorem sourceP784L2855S0O0 : source (784,2855,0,0) = some P784L2855S0O0.box := by decide +kernel
theorem sourceP784L2855S1O0 : source (784,2855,1,0) = some P784L2855S1O0.box := by decide +kernel
theorem sourceP784L2855S3O0 : source (784,2855,3,0) = some P784L2855S3O0.box := by decide +kernel
theorem sourceP784L4040S0O0 : source (784,4040,0,0) = some P784L4040S0O0.box := by decide +kernel
theorem sourceP784L4142S0O0 : source (784,4142,0,0) = some P784L4142S0O0.box := by decide +kernel
theorem sourceP784L4142S1O0 : source (784,4142,1,0) = some P784L4142S1O0.box := by decide +kernel
theorem sourceP784L4142S2O0 : source (784,4142,2,0) = some P784L4142S2O0.box := by decide +kernel
theorem sourceP784L4149S0O0 : source (784,4149,0,0) = some P784L4149S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,2233,6,0) ∨ k = (784,2291,0,0) ∨ k = (784,2291,1,0) ∨ k = (784,2319,0,0) ∨ k = (784,2319,2,0) ∨ k = (784,2594,0,0) ∨ k = (784,2594,1,0) ∨ k = (784,2594,2,0) ∨ k = (784,2855,0,0) ∨ k = (784,2855,1,0) ∨ k = (784,2855,3,0) ∨ k = (784,4040,0,0) ∨ k = (784,4142,0,0) ∨ k = (784,4142,1,0) ∨ k = (784,4142,2,0) ∨ k = (784,4149,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P784L2233S6O0.box = b := Option.some.inj (sourceP784L2233S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0008.rowP784L2233S6O0 p w inside
  · subst k
    have same : P784L2291S0O0.box = b := Option.some.inj (sourceP784L2291S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0008.rowP784L2291S0O0 p w inside
  · subst k
    have same : P784L2291S1O0.box = b := Option.some.inj (sourceP784L2291S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0008.rowP784L2291S1O0 p w inside
  · subst k
    have same : P784L2319S0O0.box = b := Option.some.inj (sourceP784L2319S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0008.rowP784L2319S0O0 p w inside
  · subst k
    have same : P784L2319S2O0.box = b := Option.some.inj (sourceP784L2319S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0008.rowP784L2319S2O0 p w inside
  · subst k
    have same : P784L2594S0O0.box = b := Option.some.inj (sourceP784L2594S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0008.rowP784L2594S0O0 p w inside
  · subst k
    have same : P784L2594S1O0.box = b := Option.some.inj (sourceP784L2594S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0008.rowP784L2594S1O0 p w inside
  · subst k
    have same : P784L2594S2O0.box = b := Option.some.inj (sourceP784L2594S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0008.rowP784L2594S2O0 p w inside
  · subst k
    have same : P784L2855S0O0.box = b := Option.some.inj (sourceP784L2855S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0008.rowP784L2855S0O0 p w inside
  · subst k
    have same : P784L2855S1O0.box = b := Option.some.inj (sourceP784L2855S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0008.rowP784L2855S1O0 p w inside
  · subst k
    have same : P784L2855S3O0.box = b := Option.some.inj (sourceP784L2855S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0008.rowP784L2855S3O0 p w inside
  · subst k
    have same : P784L4040S0O0.box = b := Option.some.inj (sourceP784L4040S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0008.rowP784L4040S0O0 p w inside
  · subst k
    have same : P784L4142S0O0.box = b := Option.some.inj (sourceP784L4142S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0008.rowP784L4142S0O0 p w inside
  · subst k
    have same : P784L4142S1O0.box = b := Option.some.inj (sourceP784L4142S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0008.rowP784L4142S1O0 p w inside
  · subst k
    have same : P784L4142S2O0.box = b := Option.some.inj (sourceP784L4142S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0008.rowP784L4142S2O0 p w inside
  · subst k
    have same : P784L4149S0O0.box = b := Option.some.inj (sourceP784L4149S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0008.rowP784L4149S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0008
