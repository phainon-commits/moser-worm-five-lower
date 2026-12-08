import Cloud.Route.Crop.AppliedLinksPart0784Block0018
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0018
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,11650,3,0),P784L11650S3O0.box),((784,11673,11,0),P784L11673S11O0.box),((784,11704,1,0),P784L11704S1O0.box),((784,11705,1,0),P784L11705S1O0.box),((784,11757,1,0),P784L11757S1O0.box),((784,11772,0,0),P784L11772S0O0.box),((784,11781,0,0),P784L11781S0O0.box),((784,11826,2,0),P784L11826S2O0.box),((784,11827,6,0),P784L11827S6O0.box),((784,11827,7,0),P784L11827S7O0.box),((784,11832,3,0),P784L11832S3O0.box),((784,11832,10,0),P784L11832S10O0.box),((784,11840,1,0),P784L11840S1O0.box),((784,11904,3,0),P784L11904S3O0.box),((784,11904,4,0),P784L11904S4O0.box),((784,11923,21,0),P784L11923S21O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L11650S3O0 : source (784,11650,3,0) = some P784L11650S3O0.box := by decide +kernel
theorem sourceP784L11673S11O0 : source (784,11673,11,0) = some P784L11673S11O0.box := by decide +kernel
theorem sourceP784L11704S1O0 : source (784,11704,1,0) = some P784L11704S1O0.box := by decide +kernel
theorem sourceP784L11705S1O0 : source (784,11705,1,0) = some P784L11705S1O0.box := by decide +kernel
theorem sourceP784L11757S1O0 : source (784,11757,1,0) = some P784L11757S1O0.box := by decide +kernel
theorem sourceP784L11772S0O0 : source (784,11772,0,0) = some P784L11772S0O0.box := by decide +kernel
theorem sourceP784L11781S0O0 : source (784,11781,0,0) = some P784L11781S0O0.box := by decide +kernel
theorem sourceP784L11826S2O0 : source (784,11826,2,0) = some P784L11826S2O0.box := by decide +kernel
theorem sourceP784L11827S6O0 : source (784,11827,6,0) = some P784L11827S6O0.box := by decide +kernel
theorem sourceP784L11827S7O0 : source (784,11827,7,0) = some P784L11827S7O0.box := by decide +kernel
theorem sourceP784L11832S3O0 : source (784,11832,3,0) = some P784L11832S3O0.box := by decide +kernel
theorem sourceP784L11832S10O0 : source (784,11832,10,0) = some P784L11832S10O0.box := by decide +kernel
theorem sourceP784L11840S1O0 : source (784,11840,1,0) = some P784L11840S1O0.box := by decide +kernel
theorem sourceP784L11904S3O0 : source (784,11904,3,0) = some P784L11904S3O0.box := by decide +kernel
theorem sourceP784L11904S4O0 : source (784,11904,4,0) = some P784L11904S4O0.box := by decide +kernel
theorem sourceP784L11923S21O0 : source (784,11923,21,0) = some P784L11923S21O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,11650,3,0) ∨ k = (784,11673,11,0) ∨ k = (784,11704,1,0) ∨ k = (784,11705,1,0) ∨ k = (784,11757,1,0) ∨ k = (784,11772,0,0) ∨ k = (784,11781,0,0) ∨ k = (784,11826,2,0) ∨ k = (784,11827,6,0) ∨ k = (784,11827,7,0) ∨ k = (784,11832,3,0) ∨ k = (784,11832,10,0) ∨ k = (784,11840,1,0) ∨ k = (784,11904,3,0) ∨ k = (784,11904,4,0) ∨ k = (784,11923,21,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P784L11650S3O0.box = b := Option.some.inj (sourceP784L11650S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0018.rowP784L11650S3O0 p w inside
  · subst k
    have same : P784L11673S11O0.box = b := Option.some.inj (sourceP784L11673S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0018.rowP784L11673S11O0 p w inside
  · subst k
    have same : P784L11704S1O0.box = b := Option.some.inj (sourceP784L11704S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0018.rowP784L11704S1O0 p w inside
  · subst k
    have same : P784L11705S1O0.box = b := Option.some.inj (sourceP784L11705S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0018.rowP784L11705S1O0 p w inside
  · subst k
    have same : P784L11757S1O0.box = b := Option.some.inj (sourceP784L11757S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0018.rowP784L11757S1O0 p w inside
  · subst k
    have same : P784L11772S0O0.box = b := Option.some.inj (sourceP784L11772S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0018.rowP784L11772S0O0 p w inside
  · subst k
    have same : P784L11781S0O0.box = b := Option.some.inj (sourceP784L11781S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0018.rowP784L11781S0O0 p w inside
  · subst k
    have same : P784L11826S2O0.box = b := Option.some.inj (sourceP784L11826S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0018.rowP784L11826S2O0 p w inside
  · subst k
    have same : P784L11827S6O0.box = b := Option.some.inj (sourceP784L11827S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0018.rowP784L11827S6O0 p w inside
  · subst k
    have same : P784L11827S7O0.box = b := Option.some.inj (sourceP784L11827S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0018.rowP784L11827S7O0 p w inside
  · subst k
    have same : P784L11832S3O0.box = b := Option.some.inj (sourceP784L11832S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0018.rowP784L11832S3O0 p w inside
  · subst k
    have same : P784L11832S10O0.box = b := Option.some.inj (sourceP784L11832S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0018.rowP784L11832S10O0 p w inside
  · subst k
    have same : P784L11840S1O0.box = b := Option.some.inj (sourceP784L11840S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0018.rowP784L11840S1O0 p w inside
  · subst k
    have same : P784L11904S3O0.box = b := Option.some.inj (sourceP784L11904S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0018.rowP784L11904S3O0 p w inside
  · subst k
    have same : P784L11904S4O0.box = b := Option.some.inj (sourceP784L11904S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0018.rowP784L11904S4O0 p w inside
  · subst k
    have same : P784L11923S21O0.box = b := Option.some.inj (sourceP784L11923S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0018.rowP784L11923S21O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0018
