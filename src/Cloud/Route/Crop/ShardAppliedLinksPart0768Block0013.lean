import Cloud.Route.Crop.AppliedLinksPart0768Block0013
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,11697,1,0),P768L11697S1O0.box),((768,11697,2,0),P768L11697S2O0.box),((768,11839,4,0),P768L11839S4O0.box),((768,11955,0,0),P768L11955S0O0.box),((768,11955,1,0),P768L11955S1O0.box),((768,11961,1,0),P768L11961S1O0.box),((768,11962,0,0),P768L11962S0O0.box),((768,11962,1,0),P768L11962S1O0.box),((768,11962,5,0),P768L11962S5O0.box),((768,11962,6,0),P768L11962S6O0.box),((768,11978,0,0),P768L11978S0O0.box),((768,11978,1,0),P768L11978S1O0.box),((768,11978,2,0),P768L11978S2O0.box),((768,11978,3,0),P768L11978S3O0.box),((768,11978,4,0),P768L11978S4O0.box),((768,11978,5,0),P768L11978S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L11697S1O0 : source (768,11697,1,0) = some P768L11697S1O0.box := by decide +kernel
theorem sourceP768L11697S2O0 : source (768,11697,2,0) = some P768L11697S2O0.box := by decide +kernel
theorem sourceP768L11839S4O0 : source (768,11839,4,0) = some P768L11839S4O0.box := by decide +kernel
theorem sourceP768L11955S0O0 : source (768,11955,0,0) = some P768L11955S0O0.box := by decide +kernel
theorem sourceP768L11955S1O0 : source (768,11955,1,0) = some P768L11955S1O0.box := by decide +kernel
theorem sourceP768L11961S1O0 : source (768,11961,1,0) = some P768L11961S1O0.box := by decide +kernel
theorem sourceP768L11962S0O0 : source (768,11962,0,0) = some P768L11962S0O0.box := by decide +kernel
theorem sourceP768L11962S1O0 : source (768,11962,1,0) = some P768L11962S1O0.box := by decide +kernel
theorem sourceP768L11962S5O0 : source (768,11962,5,0) = some P768L11962S5O0.box := by decide +kernel
theorem sourceP768L11962S6O0 : source (768,11962,6,0) = some P768L11962S6O0.box := by decide +kernel
theorem sourceP768L11978S0O0 : source (768,11978,0,0) = some P768L11978S0O0.box := by decide +kernel
theorem sourceP768L11978S1O0 : source (768,11978,1,0) = some P768L11978S1O0.box := by decide +kernel
theorem sourceP768L11978S2O0 : source (768,11978,2,0) = some P768L11978S2O0.box := by decide +kernel
theorem sourceP768L11978S3O0 : source (768,11978,3,0) = some P768L11978S3O0.box := by decide +kernel
theorem sourceP768L11978S4O0 : source (768,11978,4,0) = some P768L11978S4O0.box := by decide +kernel
theorem sourceP768L11978S5O0 : source (768,11978,5,0) = some P768L11978S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,11697,1,0) ∨ k = (768,11697,2,0) ∨ k = (768,11839,4,0) ∨ k = (768,11955,0,0) ∨ k = (768,11955,1,0) ∨ k = (768,11961,1,0) ∨ k = (768,11962,0,0) ∨ k = (768,11962,1,0) ∨ k = (768,11962,5,0) ∨ k = (768,11962,6,0) ∨ k = (768,11978,0,0) ∨ k = (768,11978,1,0) ∨ k = (768,11978,2,0) ∨ k = (768,11978,3,0) ∨ k = (768,11978,4,0) ∨ k = (768,11978,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L11697S1O0.box = b := Option.some.inj (sourceP768L11697S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0013.rowP768L11697S1O0 p w inside
  · subst k
    have same : P768L11697S2O0.box = b := Option.some.inj (sourceP768L11697S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0013.rowP768L11697S2O0 p w inside
  · subst k
    have same : P768L11839S4O0.box = b := Option.some.inj (sourceP768L11839S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0013.rowP768L11839S4O0 p w inside
  · subst k
    have same : P768L11955S0O0.box = b := Option.some.inj (sourceP768L11955S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0013.rowP768L11955S0O0 p w inside
  · subst k
    have same : P768L11955S1O0.box = b := Option.some.inj (sourceP768L11955S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0013.rowP768L11955S1O0 p w inside
  · subst k
    have same : P768L11961S1O0.box = b := Option.some.inj (sourceP768L11961S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0013.rowP768L11961S1O0 p w inside
  · subst k
    have same : P768L11962S0O0.box = b := Option.some.inj (sourceP768L11962S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0013.rowP768L11962S0O0 p w inside
  · subst k
    have same : P768L11962S1O0.box = b := Option.some.inj (sourceP768L11962S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0013.rowP768L11962S1O0 p w inside
  · subst k
    have same : P768L11962S5O0.box = b := Option.some.inj (sourceP768L11962S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0013.rowP768L11962S5O0 p w inside
  · subst k
    have same : P768L11962S6O0.box = b := Option.some.inj (sourceP768L11962S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0013.rowP768L11962S6O0 p w inside
  · subst k
    have same : P768L11978S0O0.box = b := Option.some.inj (sourceP768L11978S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0013.rowP768L11978S0O0 p w inside
  · subst k
    have same : P768L11978S1O0.box = b := Option.some.inj (sourceP768L11978S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0013.rowP768L11978S1O0 p w inside
  · subst k
    have same : P768L11978S2O0.box = b := Option.some.inj (sourceP768L11978S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0013.rowP768L11978S2O0 p w inside
  · subst k
    have same : P768L11978S3O0.box = b := Option.some.inj (sourceP768L11978S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0013.rowP768L11978S3O0 p w inside
  · subst k
    have same : P768L11978S4O0.box = b := Option.some.inj (sourceP768L11978S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0013.rowP768L11978S4O0 p w inside
  · subst k
    have same : P768L11978S5O0.box = b := Option.some.inj (sourceP768L11978S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0013.rowP768L11978S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0013
