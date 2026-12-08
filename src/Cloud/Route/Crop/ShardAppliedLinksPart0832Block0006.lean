import Cloud.Route.Crop.AppliedLinksPart0832Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0832Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((832,4477,38,0),P832L4477S38O0.box),((832,4477,39,0),P832L4477S39O0.box),((832,4477,40,0),P832L4477S40O0.box),((832,4477,50,0),P832L4477S50O0.box),((832,4477,52,0),P832L4477S52O0.box),((832,4674,0,0),P832L4674S0O0.box),((832,4674,1,0),P832L4674S1O0.box),((832,4674,2,0),P832L4674S2O0.box),((832,4674,3,0),P832L4674S3O0.box),((832,4674,4,0),P832L4674S4O0.box),((832,4674,5,0),P832L4674S5O0.box),((832,4680,0,0),P832L4680S0O0.box),((832,4680,1,0),P832L4680S1O0.box),((832,4680,2,0),P832L4680S2O0.box),((832,4713,0,0),P832L4713S0O0.box),((832,4713,1,0),P832L4713S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP832L4477S38O0 : source (832,4477,38,0) = some P832L4477S38O0.box := by decide +kernel
theorem sourceP832L4477S39O0 : source (832,4477,39,0) = some P832L4477S39O0.box := by decide +kernel
theorem sourceP832L4477S40O0 : source (832,4477,40,0) = some P832L4477S40O0.box := by decide +kernel
theorem sourceP832L4477S50O0 : source (832,4477,50,0) = some P832L4477S50O0.box := by decide +kernel
theorem sourceP832L4477S52O0 : source (832,4477,52,0) = some P832L4477S52O0.box := by decide +kernel
theorem sourceP832L4674S0O0 : source (832,4674,0,0) = some P832L4674S0O0.box := by decide +kernel
theorem sourceP832L4674S1O0 : source (832,4674,1,0) = some P832L4674S1O0.box := by decide +kernel
theorem sourceP832L4674S2O0 : source (832,4674,2,0) = some P832L4674S2O0.box := by decide +kernel
theorem sourceP832L4674S3O0 : source (832,4674,3,0) = some P832L4674S3O0.box := by decide +kernel
theorem sourceP832L4674S4O0 : source (832,4674,4,0) = some P832L4674S4O0.box := by decide +kernel
theorem sourceP832L4674S5O0 : source (832,4674,5,0) = some P832L4674S5O0.box := by decide +kernel
theorem sourceP832L4680S0O0 : source (832,4680,0,0) = some P832L4680S0O0.box := by decide +kernel
theorem sourceP832L4680S1O0 : source (832,4680,1,0) = some P832L4680S1O0.box := by decide +kernel
theorem sourceP832L4680S2O0 : source (832,4680,2,0) = some P832L4680S2O0.box := by decide +kernel
theorem sourceP832L4713S0O0 : source (832,4713,0,0) = some P832L4713S0O0.box := by decide +kernel
theorem sourceP832L4713S1O0 : source (832,4713,1,0) = some P832L4713S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (832,4477,38,0) ∨ k = (832,4477,39,0) ∨ k = (832,4477,40,0) ∨ k = (832,4477,50,0) ∨ k = (832,4477,52,0) ∨ k = (832,4674,0,0) ∨ k = (832,4674,1,0) ∨ k = (832,4674,2,0) ∨ k = (832,4674,3,0) ∨ k = (832,4674,4,0) ∨ k = (832,4674,5,0) ∨ k = (832,4680,0,0) ∨ k = (832,4680,1,0) ∨ k = (832,4680,2,0) ∨ k = (832,4713,0,0) ∨ k = (832,4713,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0832.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P832L4477S38O0.box = b := Option.some.inj (sourceP832L4477S38O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0006.rowP832L4477S38O0 p w inside
  · subst k
    have same : P832L4477S39O0.box = b := Option.some.inj (sourceP832L4477S39O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0006.rowP832L4477S39O0 p w inside
  · subst k
    have same : P832L4477S40O0.box = b := Option.some.inj (sourceP832L4477S40O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0006.rowP832L4477S40O0 p w inside
  · subst k
    have same : P832L4477S50O0.box = b := Option.some.inj (sourceP832L4477S50O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0006.rowP832L4477S50O0 p w inside
  · subst k
    have same : P832L4477S52O0.box = b := Option.some.inj (sourceP832L4477S52O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0006.rowP832L4477S52O0 p w inside
  · subst k
    have same : P832L4674S0O0.box = b := Option.some.inj (sourceP832L4674S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0006.rowP832L4674S0O0 p w inside
  · subst k
    have same : P832L4674S1O0.box = b := Option.some.inj (sourceP832L4674S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0006.rowP832L4674S1O0 p w inside
  · subst k
    have same : P832L4674S2O0.box = b := Option.some.inj (sourceP832L4674S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0006.rowP832L4674S2O0 p w inside
  · subst k
    have same : P832L4674S3O0.box = b := Option.some.inj (sourceP832L4674S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0006.rowP832L4674S3O0 p w inside
  · subst k
    have same : P832L4674S4O0.box = b := Option.some.inj (sourceP832L4674S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0006.rowP832L4674S4O0 p w inside
  · subst k
    have same : P832L4674S5O0.box = b := Option.some.inj (sourceP832L4674S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0006.rowP832L4674S5O0 p w inside
  · subst k
    have same : P832L4680S0O0.box = b := Option.some.inj (sourceP832L4680S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0006.rowP832L4680S0O0 p w inside
  · subst k
    have same : P832L4680S1O0.box = b := Option.some.inj (sourceP832L4680S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0006.rowP832L4680S1O0 p w inside
  · subst k
    have same : P832L4680S2O0.box = b := Option.some.inj (sourceP832L4680S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0006.rowP832L4680S2O0 p w inside
  · subst k
    have same : P832L4713S0O0.box = b := Option.some.inj (sourceP832L4713S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0006.rowP832L4713S0O0 p w inside
  · subst k
    have same : P832L4713S1O0.box = b := Option.some.inj (sourceP832L4713S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0006.rowP832L4713S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0832Block0006
