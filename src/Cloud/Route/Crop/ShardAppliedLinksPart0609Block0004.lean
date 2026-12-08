import Cloud.Route.Crop.AppliedLinksPart0609Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0609Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((609,1899,2,0),P609L1899S2O0.box),((609,1899,3,0),P609L1899S3O0.box),((609,1899,4,0),P609L1899S4O0.box),((609,1900,0,0),P609L1900S0O0.box),((609,1900,1,0),P609L1900S1O0.box),((609,1900,2,0),P609L1900S2O0.box),((609,1906,0,0),P609L1906S0O0.box),((609,1906,1,0),P609L1906S1O0.box),((609,1906,2,0),P609L1906S2O0.box),((609,1906,3,0),P609L1906S3O0.box),((609,1906,4,0),P609L1906S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP609L1899S2O0 : source (609,1899,2,0) = some P609L1899S2O0.box := by decide +kernel
theorem sourceP609L1899S3O0 : source (609,1899,3,0) = some P609L1899S3O0.box := by decide +kernel
theorem sourceP609L1899S4O0 : source (609,1899,4,0) = some P609L1899S4O0.box := by decide +kernel
theorem sourceP609L1900S0O0 : source (609,1900,0,0) = some P609L1900S0O0.box := by decide +kernel
theorem sourceP609L1900S1O0 : source (609,1900,1,0) = some P609L1900S1O0.box := by decide +kernel
theorem sourceP609L1900S2O0 : source (609,1900,2,0) = some P609L1900S2O0.box := by decide +kernel
theorem sourceP609L1906S0O0 : source (609,1906,0,0) = some P609L1906S0O0.box := by decide +kernel
theorem sourceP609L1906S1O0 : source (609,1906,1,0) = some P609L1906S1O0.box := by decide +kernel
theorem sourceP609L1906S2O0 : source (609,1906,2,0) = some P609L1906S2O0.box := by decide +kernel
theorem sourceP609L1906S3O0 : source (609,1906,3,0) = some P609L1906S3O0.box := by decide +kernel
theorem sourceP609L1906S4O0 : source (609,1906,4,0) = some P609L1906S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (609,1899,2,0) ∨ k = (609,1899,3,0) ∨ k = (609,1899,4,0) ∨ k = (609,1900,0,0) ∨ k = (609,1900,1,0) ∨ k = (609,1900,2,0) ∨ k = (609,1906,0,0) ∨ k = (609,1906,1,0) ∨ k = (609,1906,2,0) ∨ k = (609,1906,3,0) ∨ k = (609,1906,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0609.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · subst k
    have same : P609L1899S2O0.box = b := Option.some.inj (sourceP609L1899S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0004.rowP609L1899S2O0 p w inside
  · subst k
    have same : P609L1899S3O0.box = b := Option.some.inj (sourceP609L1899S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0004.rowP609L1899S3O0 p w inside
  · subst k
    have same : P609L1899S4O0.box = b := Option.some.inj (sourceP609L1899S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0004.rowP609L1899S4O0 p w inside
  · subst k
    have same : P609L1900S0O0.box = b := Option.some.inj (sourceP609L1900S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0004.rowP609L1900S0O0 p w inside
  · subst k
    have same : P609L1900S1O0.box = b := Option.some.inj (sourceP609L1900S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0004.rowP609L1900S1O0 p w inside
  · subst k
    have same : P609L1900S2O0.box = b := Option.some.inj (sourceP609L1900S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0004.rowP609L1900S2O0 p w inside
  · subst k
    have same : P609L1906S0O0.box = b := Option.some.inj (sourceP609L1906S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0004.rowP609L1906S0O0 p w inside
  · subst k
    have same : P609L1906S1O0.box = b := Option.some.inj (sourceP609L1906S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0004.rowP609L1906S1O0 p w inside
  · subst k
    have same : P609L1906S2O0.box = b := Option.some.inj (sourceP609L1906S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0004.rowP609L1906S2O0 p w inside
  · subst k
    have same : P609L1906S3O0.box = b := Option.some.inj (sourceP609L1906S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0004.rowP609L1906S3O0 p w inside
  · subst k
    have same : P609L1906S4O0.box = b := Option.some.inj (sourceP609L1906S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0609Block0004.rowP609L1906S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0609Block0004
