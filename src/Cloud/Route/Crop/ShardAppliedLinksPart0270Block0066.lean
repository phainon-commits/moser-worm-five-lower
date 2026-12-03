import Cloud.Route.Crop.AppliedLinksPart0270Block0066
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0066
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,21006,1,0),P270L21006S1O0.box),((270,21006,3,0),P270L21006S3O0.box),((270,21172,0,0),P270L21172S0O0.box),((270,21172,1,0),P270L21172S1O0.box),((270,21236,0,0),P270L21236S0O0.box),((270,21236,1,0),P270L21236S1O0.box),((270,21236,2,0),P270L21236S2O0.box),((270,21328,1,0),P270L21328S1O0.box),((270,21328,3,0),P270L21328S3O0.box),((270,21331,0,0),P270L21331S0O0.box),((270,21344,0,0),P270L21344S0O0.box),((270,21368,1,0),P270L21368S1O0.box),((270,21410,0,0),P270L21410S0O0.box),((270,21414,0,0),P270L21414S0O0.box),((270,21414,1,0),P270L21414S1O0.box),((270,21414,2,0),P270L21414S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L21006S1O0 : source (270,21006,1,0) = some P270L21006S1O0.box := by decide +kernel
theorem sourceP270L21006S3O0 : source (270,21006,3,0) = some P270L21006S3O0.box := by decide +kernel
theorem sourceP270L21172S0O0 : source (270,21172,0,0) = some P270L21172S0O0.box := by decide +kernel
theorem sourceP270L21172S1O0 : source (270,21172,1,0) = some P270L21172S1O0.box := by decide +kernel
theorem sourceP270L21236S0O0 : source (270,21236,0,0) = some P270L21236S0O0.box := by decide +kernel
theorem sourceP270L21236S1O0 : source (270,21236,1,0) = some P270L21236S1O0.box := by decide +kernel
theorem sourceP270L21236S2O0 : source (270,21236,2,0) = some P270L21236S2O0.box := by decide +kernel
theorem sourceP270L21328S1O0 : source (270,21328,1,0) = some P270L21328S1O0.box := by decide +kernel
theorem sourceP270L21328S3O0 : source (270,21328,3,0) = some P270L21328S3O0.box := by decide +kernel
theorem sourceP270L21331S0O0 : source (270,21331,0,0) = some P270L21331S0O0.box := by decide +kernel
theorem sourceP270L21344S0O0 : source (270,21344,0,0) = some P270L21344S0O0.box := by decide +kernel
theorem sourceP270L21368S1O0 : source (270,21368,1,0) = some P270L21368S1O0.box := by decide +kernel
theorem sourceP270L21410S0O0 : source (270,21410,0,0) = some P270L21410S0O0.box := by decide +kernel
theorem sourceP270L21414S0O0 : source (270,21414,0,0) = some P270L21414S0O0.box := by decide +kernel
theorem sourceP270L21414S1O0 : source (270,21414,1,0) = some P270L21414S1O0.box := by decide +kernel
theorem sourceP270L21414S2O0 : source (270,21414,2,0) = some P270L21414S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,21006,1,0) ∨ k = (270,21006,3,0) ∨ k = (270,21172,0,0) ∨ k = (270,21172,1,0) ∨ k = (270,21236,0,0) ∨ k = (270,21236,1,0) ∨ k = (270,21236,2,0) ∨ k = (270,21328,1,0) ∨ k = (270,21328,3,0) ∨ k = (270,21331,0,0) ∨ k = (270,21344,0,0) ∨ k = (270,21368,1,0) ∨ k = (270,21410,0,0) ∨ k = (270,21414,0,0) ∨ k = (270,21414,1,0) ∨ k = (270,21414,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L21006S1O0.box = b := Option.some.inj (sourceP270L21006S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0066.rowP270L21006S1O0 p w inside
  · subst k
    have same : P270L21006S3O0.box = b := Option.some.inj (sourceP270L21006S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0066.rowP270L21006S3O0 p w inside
  · subst k
    have same : P270L21172S0O0.box = b := Option.some.inj (sourceP270L21172S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0066.rowP270L21172S0O0 p w inside
  · subst k
    have same : P270L21172S1O0.box = b := Option.some.inj (sourceP270L21172S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0066.rowP270L21172S1O0 p w inside
  · subst k
    have same : P270L21236S0O0.box = b := Option.some.inj (sourceP270L21236S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0066.rowP270L21236S0O0 p w inside
  · subst k
    have same : P270L21236S1O0.box = b := Option.some.inj (sourceP270L21236S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0066.rowP270L21236S1O0 p w inside
  · subst k
    have same : P270L21236S2O0.box = b := Option.some.inj (sourceP270L21236S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0066.rowP270L21236S2O0 p w inside
  · subst k
    have same : P270L21328S1O0.box = b := Option.some.inj (sourceP270L21328S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0066.rowP270L21328S1O0 p w inside
  · subst k
    have same : P270L21328S3O0.box = b := Option.some.inj (sourceP270L21328S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0066.rowP270L21328S3O0 p w inside
  · subst k
    have same : P270L21331S0O0.box = b := Option.some.inj (sourceP270L21331S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0066.rowP270L21331S0O0 p w inside
  · subst k
    have same : P270L21344S0O0.box = b := Option.some.inj (sourceP270L21344S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0066.rowP270L21344S0O0 p w inside
  · subst k
    have same : P270L21368S1O0.box = b := Option.some.inj (sourceP270L21368S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0066.rowP270L21368S1O0 p w inside
  · subst k
    have same : P270L21410S0O0.box = b := Option.some.inj (sourceP270L21410S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0066.rowP270L21410S0O0 p w inside
  · subst k
    have same : P270L21414S0O0.box = b := Option.some.inj (sourceP270L21414S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0066.rowP270L21414S0O0 p w inside
  · subst k
    have same : P270L21414S1O0.box = b := Option.some.inj (sourceP270L21414S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0066.rowP270L21414S1O0 p w inside
  · subst k
    have same : P270L21414S2O0.box = b := Option.some.inj (sourceP270L21414S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0066.rowP270L21414S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0066
