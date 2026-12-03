import Cloud.Route.Crop.AppliedLinksPart0065Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0065Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((65,313,1,0),P65L313S1O0.box),((65,313,2,0),P65L313S2O0.box),((65,313,3,0),P65L313S3O0.box),((65,313,4,0),P65L313S4O0.box),((65,367,0,0),P65L367S0O0.box),((65,419,3,0),P65L419S3O0.box),((65,425,0,0),P65L425S0O0.box),((65,425,2,0),P65L425S2O0.box),((65,427,0,0),P65L427S0O0.box),((65,427,1,0),P65L427S1O0.box),((65,427,2,0),P65L427S2O0.box),((65,427,3,0),P65L427S3O0.box),((65,427,5,0),P65L427S5O0.box),((65,439,0,0),P65L439S0O0.box),((65,439,2,0),P65L439S2O0.box),((65,444,0,0),P65L444S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP65L313S1O0 : source (65,313,1,0) = some P65L313S1O0.box := by decide +kernel
theorem sourceP65L313S2O0 : source (65,313,2,0) = some P65L313S2O0.box := by decide +kernel
theorem sourceP65L313S3O0 : source (65,313,3,0) = some P65L313S3O0.box := by decide +kernel
theorem sourceP65L313S4O0 : source (65,313,4,0) = some P65L313S4O0.box := by decide +kernel
theorem sourceP65L367S0O0 : source (65,367,0,0) = some P65L367S0O0.box := by decide +kernel
theorem sourceP65L419S3O0 : source (65,419,3,0) = some P65L419S3O0.box := by decide +kernel
theorem sourceP65L425S0O0 : source (65,425,0,0) = some P65L425S0O0.box := by decide +kernel
theorem sourceP65L425S2O0 : source (65,425,2,0) = some P65L425S2O0.box := by decide +kernel
theorem sourceP65L427S0O0 : source (65,427,0,0) = some P65L427S0O0.box := by decide +kernel
theorem sourceP65L427S1O0 : source (65,427,1,0) = some P65L427S1O0.box := by decide +kernel
theorem sourceP65L427S2O0 : source (65,427,2,0) = some P65L427S2O0.box := by decide +kernel
theorem sourceP65L427S3O0 : source (65,427,3,0) = some P65L427S3O0.box := by decide +kernel
theorem sourceP65L427S5O0 : source (65,427,5,0) = some P65L427S5O0.box := by decide +kernel
theorem sourceP65L439S0O0 : source (65,439,0,0) = some P65L439S0O0.box := by decide +kernel
theorem sourceP65L439S2O0 : source (65,439,2,0) = some P65L439S2O0.box := by decide +kernel
theorem sourceP65L444S0O0 : source (65,444,0,0) = some P65L444S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (65,313,1,0) ∨ k = (65,313,2,0) ∨ k = (65,313,3,0) ∨ k = (65,313,4,0) ∨ k = (65,367,0,0) ∨ k = (65,419,3,0) ∨ k = (65,425,0,0) ∨ k = (65,425,2,0) ∨ k = (65,427,0,0) ∨ k = (65,427,1,0) ∨ k = (65,427,2,0) ∨ k = (65,427,3,0) ∨ k = (65,427,5,0) ∨ k = (65,439,0,0) ∨ k = (65,439,2,0) ∨ k = (65,444,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0065.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P65L313S1O0.box = b := Option.some.inj (sourceP65L313S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0065Block0000.rowP65L313S1O0 p w inside
  · subst k
    have same : P65L313S2O0.box = b := Option.some.inj (sourceP65L313S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0065Block0000.rowP65L313S2O0 p w inside
  · subst k
    have same : P65L313S3O0.box = b := Option.some.inj (sourceP65L313S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0065Block0000.rowP65L313S3O0 p w inside
  · subst k
    have same : P65L313S4O0.box = b := Option.some.inj (sourceP65L313S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0065Block0000.rowP65L313S4O0 p w inside
  · subst k
    have same : P65L367S0O0.box = b := Option.some.inj (sourceP65L367S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0065Block0000.rowP65L367S0O0 p w inside
  · subst k
    have same : P65L419S3O0.box = b := Option.some.inj (sourceP65L419S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0065Block0000.rowP65L419S3O0 p w inside
  · subst k
    have same : P65L425S0O0.box = b := Option.some.inj (sourceP65L425S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0065Block0000.rowP65L425S0O0 p w inside
  · subst k
    have same : P65L425S2O0.box = b := Option.some.inj (sourceP65L425S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0065Block0000.rowP65L425S2O0 p w inside
  · subst k
    have same : P65L427S0O0.box = b := Option.some.inj (sourceP65L427S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0065Block0000.rowP65L427S0O0 p w inside
  · subst k
    have same : P65L427S1O0.box = b := Option.some.inj (sourceP65L427S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0065Block0000.rowP65L427S1O0 p w inside
  · subst k
    have same : P65L427S2O0.box = b := Option.some.inj (sourceP65L427S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0065Block0000.rowP65L427S2O0 p w inside
  · subst k
    have same : P65L427S3O0.box = b := Option.some.inj (sourceP65L427S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0065Block0000.rowP65L427S3O0 p w inside
  · subst k
    have same : P65L427S5O0.box = b := Option.some.inj (sourceP65L427S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0065Block0000.rowP65L427S5O0 p w inside
  · subst k
    have same : P65L439S0O0.box = b := Option.some.inj (sourceP65L439S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0065Block0000.rowP65L439S0O0 p w inside
  · subst k
    have same : P65L439S2O0.box = b := Option.some.inj (sourceP65L439S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0065Block0000.rowP65L439S2O0 p w inside
  · subst k
    have same : P65L444S0O0.box = b := Option.some.inj (sourceP65L444S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0065Block0000.rowP65L444S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0065Block0000
