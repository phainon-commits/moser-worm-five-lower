import Cloud.Route.Crop.AppliedLinksPart0880Block0032
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0032
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,17091,1,0),P880L17091S1O0.box),((880,17091,2,0),P880L17091S2O0.box),((880,17091,3,0),P880L17091S3O0.box),((880,17091,4,0),P880L17091S4O0.box),((880,17218,0,0),P880L17218S0O0.box),((880,17253,0,0),P880L17253S0O0.box),((880,17253,1,0),P880L17253S1O0.box),((880,17291,1,0),P880L17291S1O0.box),((880,17452,1,0),P880L17452S1O0.box),((880,17476,0,0),P880L17476S0O0.box),((880,17476,2,0),P880L17476S2O0.box),((880,17651,1,0),P880L17651S1O0.box),((880,17651,2,0),P880L17651S2O0.box),((880,17651,3,0),P880L17651S3O0.box),((880,17869,2,0),P880L17869S2O0.box),((880,17932,0,0),P880L17932S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L17091S1O0 : source (880,17091,1,0) = some P880L17091S1O0.box := by decide +kernel
theorem sourceP880L17091S2O0 : source (880,17091,2,0) = some P880L17091S2O0.box := by decide +kernel
theorem sourceP880L17091S3O0 : source (880,17091,3,0) = some P880L17091S3O0.box := by decide +kernel
theorem sourceP880L17091S4O0 : source (880,17091,4,0) = some P880L17091S4O0.box := by decide +kernel
theorem sourceP880L17218S0O0 : source (880,17218,0,0) = some P880L17218S0O0.box := by decide +kernel
theorem sourceP880L17253S0O0 : source (880,17253,0,0) = some P880L17253S0O0.box := by decide +kernel
theorem sourceP880L17253S1O0 : source (880,17253,1,0) = some P880L17253S1O0.box := by decide +kernel
theorem sourceP880L17291S1O0 : source (880,17291,1,0) = some P880L17291S1O0.box := by decide +kernel
theorem sourceP880L17452S1O0 : source (880,17452,1,0) = some P880L17452S1O0.box := by decide +kernel
theorem sourceP880L17476S0O0 : source (880,17476,0,0) = some P880L17476S0O0.box := by decide +kernel
theorem sourceP880L17476S2O0 : source (880,17476,2,0) = some P880L17476S2O0.box := by decide +kernel
theorem sourceP880L17651S1O0 : source (880,17651,1,0) = some P880L17651S1O0.box := by decide +kernel
theorem sourceP880L17651S2O0 : source (880,17651,2,0) = some P880L17651S2O0.box := by decide +kernel
theorem sourceP880L17651S3O0 : source (880,17651,3,0) = some P880L17651S3O0.box := by decide +kernel
theorem sourceP880L17869S2O0 : source (880,17869,2,0) = some P880L17869S2O0.box := by decide +kernel
theorem sourceP880L17932S0O0 : source (880,17932,0,0) = some P880L17932S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,17091,1,0) ∨ k = (880,17091,2,0) ∨ k = (880,17091,3,0) ∨ k = (880,17091,4,0) ∨ k = (880,17218,0,0) ∨ k = (880,17253,0,0) ∨ k = (880,17253,1,0) ∨ k = (880,17291,1,0) ∨ k = (880,17452,1,0) ∨ k = (880,17476,0,0) ∨ k = (880,17476,2,0) ∨ k = (880,17651,1,0) ∨ k = (880,17651,2,0) ∨ k = (880,17651,3,0) ∨ k = (880,17869,2,0) ∨ k = (880,17932,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L17091S1O0.box = b := Option.some.inj (sourceP880L17091S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0032.rowP880L17091S1O0 p w inside
  · subst k
    have same : P880L17091S2O0.box = b := Option.some.inj (sourceP880L17091S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0032.rowP880L17091S2O0 p w inside
  · subst k
    have same : P880L17091S3O0.box = b := Option.some.inj (sourceP880L17091S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0032.rowP880L17091S3O0 p w inside
  · subst k
    have same : P880L17091S4O0.box = b := Option.some.inj (sourceP880L17091S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0032.rowP880L17091S4O0 p w inside
  · subst k
    have same : P880L17218S0O0.box = b := Option.some.inj (sourceP880L17218S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0032.rowP880L17218S0O0 p w inside
  · subst k
    have same : P880L17253S0O0.box = b := Option.some.inj (sourceP880L17253S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0032.rowP880L17253S0O0 p w inside
  · subst k
    have same : P880L17253S1O0.box = b := Option.some.inj (sourceP880L17253S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0032.rowP880L17253S1O0 p w inside
  · subst k
    have same : P880L17291S1O0.box = b := Option.some.inj (sourceP880L17291S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0032.rowP880L17291S1O0 p w inside
  · subst k
    have same : P880L17452S1O0.box = b := Option.some.inj (sourceP880L17452S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0032.rowP880L17452S1O0 p w inside
  · subst k
    have same : P880L17476S0O0.box = b := Option.some.inj (sourceP880L17476S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0032.rowP880L17476S0O0 p w inside
  · subst k
    have same : P880L17476S2O0.box = b := Option.some.inj (sourceP880L17476S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0032.rowP880L17476S2O0 p w inside
  · subst k
    have same : P880L17651S1O0.box = b := Option.some.inj (sourceP880L17651S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0032.rowP880L17651S1O0 p w inside
  · subst k
    have same : P880L17651S2O0.box = b := Option.some.inj (sourceP880L17651S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0032.rowP880L17651S2O0 p w inside
  · subst k
    have same : P880L17651S3O0.box = b := Option.some.inj (sourceP880L17651S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0032.rowP880L17651S3O0 p w inside
  · subst k
    have same : P880L17869S2O0.box = b := Option.some.inj (sourceP880L17869S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0032.rowP880L17869S2O0 p w inside
  · subst k
    have same : P880L17932S0O0.box = b := Option.some.inj (sourceP880L17932S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0032.rowP880L17932S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0032
