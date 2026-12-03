import Cloud.Route.Crop.AppliedLinksPart0513Block0015
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0015
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,4793,9,0),P513L4793S9O0.box),((513,4840,1,0),P513L4840S1O0.box),((513,4840,2,0),P513L4840S2O0.box),((513,4840,3,0),P513L4840S3O0.box),((513,4840,4,0),P513L4840S4O0.box),((513,4852,5,0),P513L4852S5O0.box),((513,4869,5,0),P513L4869S5O0.box),((513,4876,1,0),P513L4876S1O0.box),((513,4953,0,0),P513L4953S0O0.box),((513,4959,0,0),P513L4959S0O0.box),((513,4971,1,0),P513L4971S1O0.box),((513,5028,0,0),P513L5028S0O0.box),((513,5114,0,0),P513L5114S0O0.box),((513,5305,1,0),P513L5305S1O0.box),((513,5305,3,0),P513L5305S3O0.box),((513,5305,4,0),P513L5305S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L4793S9O0 : source (513,4793,9,0) = some P513L4793S9O0.box := by decide +kernel
theorem sourceP513L4840S1O0 : source (513,4840,1,0) = some P513L4840S1O0.box := by decide +kernel
theorem sourceP513L4840S2O0 : source (513,4840,2,0) = some P513L4840S2O0.box := by decide +kernel
theorem sourceP513L4840S3O0 : source (513,4840,3,0) = some P513L4840S3O0.box := by decide +kernel
theorem sourceP513L4840S4O0 : source (513,4840,4,0) = some P513L4840S4O0.box := by decide +kernel
theorem sourceP513L4852S5O0 : source (513,4852,5,0) = some P513L4852S5O0.box := by decide +kernel
theorem sourceP513L4869S5O0 : source (513,4869,5,0) = some P513L4869S5O0.box := by decide +kernel
theorem sourceP513L4876S1O0 : source (513,4876,1,0) = some P513L4876S1O0.box := by decide +kernel
theorem sourceP513L4953S0O0 : source (513,4953,0,0) = some P513L4953S0O0.box := by decide +kernel
theorem sourceP513L4959S0O0 : source (513,4959,0,0) = some P513L4959S0O0.box := by decide +kernel
theorem sourceP513L4971S1O0 : source (513,4971,1,0) = some P513L4971S1O0.box := by decide +kernel
theorem sourceP513L5028S0O0 : source (513,5028,0,0) = some P513L5028S0O0.box := by decide +kernel
theorem sourceP513L5114S0O0 : source (513,5114,0,0) = some P513L5114S0O0.box := by decide +kernel
theorem sourceP513L5305S1O0 : source (513,5305,1,0) = some P513L5305S1O0.box := by decide +kernel
theorem sourceP513L5305S3O0 : source (513,5305,3,0) = some P513L5305S3O0.box := by decide +kernel
theorem sourceP513L5305S4O0 : source (513,5305,4,0) = some P513L5305S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,4793,9,0) ∨ k = (513,4840,1,0) ∨ k = (513,4840,2,0) ∨ k = (513,4840,3,0) ∨ k = (513,4840,4,0) ∨ k = (513,4852,5,0) ∨ k = (513,4869,5,0) ∨ k = (513,4876,1,0) ∨ k = (513,4953,0,0) ∨ k = (513,4959,0,0) ∨ k = (513,4971,1,0) ∨ k = (513,5028,0,0) ∨ k = (513,5114,0,0) ∨ k = (513,5305,1,0) ∨ k = (513,5305,3,0) ∨ k = (513,5305,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L4793S9O0.box = b := Option.some.inj (sourceP513L4793S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0015.rowP513L4793S9O0 p w inside
  · subst k
    have same : P513L4840S1O0.box = b := Option.some.inj (sourceP513L4840S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0015.rowP513L4840S1O0 p w inside
  · subst k
    have same : P513L4840S2O0.box = b := Option.some.inj (sourceP513L4840S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0015.rowP513L4840S2O0 p w inside
  · subst k
    have same : P513L4840S3O0.box = b := Option.some.inj (sourceP513L4840S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0015.rowP513L4840S3O0 p w inside
  · subst k
    have same : P513L4840S4O0.box = b := Option.some.inj (sourceP513L4840S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0015.rowP513L4840S4O0 p w inside
  · subst k
    have same : P513L4852S5O0.box = b := Option.some.inj (sourceP513L4852S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0015.rowP513L4852S5O0 p w inside
  · subst k
    have same : P513L4869S5O0.box = b := Option.some.inj (sourceP513L4869S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0015.rowP513L4869S5O0 p w inside
  · subst k
    have same : P513L4876S1O0.box = b := Option.some.inj (sourceP513L4876S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0015.rowP513L4876S1O0 p w inside
  · subst k
    have same : P513L4953S0O0.box = b := Option.some.inj (sourceP513L4953S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0015.rowP513L4953S0O0 p w inside
  · subst k
    have same : P513L4959S0O0.box = b := Option.some.inj (sourceP513L4959S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0015.rowP513L4959S0O0 p w inside
  · subst k
    have same : P513L4971S1O0.box = b := Option.some.inj (sourceP513L4971S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0015.rowP513L4971S1O0 p w inside
  · subst k
    have same : P513L5028S0O0.box = b := Option.some.inj (sourceP513L5028S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0015.rowP513L5028S0O0 p w inside
  · subst k
    have same : P513L5114S0O0.box = b := Option.some.inj (sourceP513L5114S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0015.rowP513L5114S0O0 p w inside
  · subst k
    have same : P513L5305S1O0.box = b := Option.some.inj (sourceP513L5305S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0015.rowP513L5305S1O0 p w inside
  · subst k
    have same : P513L5305S3O0.box = b := Option.some.inj (sourceP513L5305S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0015.rowP513L5305S3O0 p w inside
  · subst k
    have same : P513L5305S4O0.box = b := Option.some.inj (sourceP513L5305S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0015.rowP513L5305S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0015
