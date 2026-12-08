import Cloud.Route.Crop.AppliedLinksPart0270Block0037
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0037
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,8585,2,0),P270L8585S2O0.box),((270,8596,0,0),P270L8596S0O0.box),((270,8601,0,0),P270L8601S0O0.box),((270,8601,1,0),P270L8601S1O0.box),((270,8601,2,0),P270L8601S2O0.box),((270,8601,3,0),P270L8601S3O0.box),((270,8611,0,0),P270L8611S0O0.box),((270,8618,0,0),P270L8618S0O0.box),((270,8618,1,0),P270L8618S1O0.box),((270,8618,2,0),P270L8618S2O0.box),((270,8618,3,0),P270L8618S3O0.box),((270,8638,0,0),P270L8638S0O0.box),((270,8641,0,0),P270L8641S0O0.box),((270,8641,1,0),P270L8641S1O0.box),((270,8645,0,0),P270L8645S0O0.box),((270,8678,0,0),P270L8678S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L8585S2O0 : source (270,8585,2,0) = some P270L8585S2O0.box := by decide +kernel
theorem sourceP270L8596S0O0 : source (270,8596,0,0) = some P270L8596S0O0.box := by decide +kernel
theorem sourceP270L8601S0O0 : source (270,8601,0,0) = some P270L8601S0O0.box := by decide +kernel
theorem sourceP270L8601S1O0 : source (270,8601,1,0) = some P270L8601S1O0.box := by decide +kernel
theorem sourceP270L8601S2O0 : source (270,8601,2,0) = some P270L8601S2O0.box := by decide +kernel
theorem sourceP270L8601S3O0 : source (270,8601,3,0) = some P270L8601S3O0.box := by decide +kernel
theorem sourceP270L8611S0O0 : source (270,8611,0,0) = some P270L8611S0O0.box := by decide +kernel
theorem sourceP270L8618S0O0 : source (270,8618,0,0) = some P270L8618S0O0.box := by decide +kernel
theorem sourceP270L8618S1O0 : source (270,8618,1,0) = some P270L8618S1O0.box := by decide +kernel
theorem sourceP270L8618S2O0 : source (270,8618,2,0) = some P270L8618S2O0.box := by decide +kernel
theorem sourceP270L8618S3O0 : source (270,8618,3,0) = some P270L8618S3O0.box := by decide +kernel
theorem sourceP270L8638S0O0 : source (270,8638,0,0) = some P270L8638S0O0.box := by decide +kernel
theorem sourceP270L8641S0O0 : source (270,8641,0,0) = some P270L8641S0O0.box := by decide +kernel
theorem sourceP270L8641S1O0 : source (270,8641,1,0) = some P270L8641S1O0.box := by decide +kernel
theorem sourceP270L8645S0O0 : source (270,8645,0,0) = some P270L8645S0O0.box := by decide +kernel
theorem sourceP270L8678S0O0 : source (270,8678,0,0) = some P270L8678S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,8585,2,0) ∨ k = (270,8596,0,0) ∨ k = (270,8601,0,0) ∨ k = (270,8601,1,0) ∨ k = (270,8601,2,0) ∨ k = (270,8601,3,0) ∨ k = (270,8611,0,0) ∨ k = (270,8618,0,0) ∨ k = (270,8618,1,0) ∨ k = (270,8618,2,0) ∨ k = (270,8618,3,0) ∨ k = (270,8638,0,0) ∨ k = (270,8641,0,0) ∨ k = (270,8641,1,0) ∨ k = (270,8645,0,0) ∨ k = (270,8678,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L8585S2O0.box = b := Option.some.inj (sourceP270L8585S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0037.rowP270L8585S2O0 p w inside
  · subst k
    have same : P270L8596S0O0.box = b := Option.some.inj (sourceP270L8596S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0037.rowP270L8596S0O0 p w inside
  · subst k
    have same : P270L8601S0O0.box = b := Option.some.inj (sourceP270L8601S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0037.rowP270L8601S0O0 p w inside
  · subst k
    have same : P270L8601S1O0.box = b := Option.some.inj (sourceP270L8601S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0037.rowP270L8601S1O0 p w inside
  · subst k
    have same : P270L8601S2O0.box = b := Option.some.inj (sourceP270L8601S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0037.rowP270L8601S2O0 p w inside
  · subst k
    have same : P270L8601S3O0.box = b := Option.some.inj (sourceP270L8601S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0037.rowP270L8601S3O0 p w inside
  · subst k
    have same : P270L8611S0O0.box = b := Option.some.inj (sourceP270L8611S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0037.rowP270L8611S0O0 p w inside
  · subst k
    have same : P270L8618S0O0.box = b := Option.some.inj (sourceP270L8618S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0037.rowP270L8618S0O0 p w inside
  · subst k
    have same : P270L8618S1O0.box = b := Option.some.inj (sourceP270L8618S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0037.rowP270L8618S1O0 p w inside
  · subst k
    have same : P270L8618S2O0.box = b := Option.some.inj (sourceP270L8618S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0037.rowP270L8618S2O0 p w inside
  · subst k
    have same : P270L8618S3O0.box = b := Option.some.inj (sourceP270L8618S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0037.rowP270L8618S3O0 p w inside
  · subst k
    have same : P270L8638S0O0.box = b := Option.some.inj (sourceP270L8638S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0037.rowP270L8638S0O0 p w inside
  · subst k
    have same : P270L8641S0O0.box = b := Option.some.inj (sourceP270L8641S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0037.rowP270L8641S0O0 p w inside
  · subst k
    have same : P270L8641S1O0.box = b := Option.some.inj (sourceP270L8641S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0037.rowP270L8641S1O0 p w inside
  · subst k
    have same : P270L8645S0O0.box = b := Option.some.inj (sourceP270L8645S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0037.rowP270L8645S0O0 p w inside
  · subst k
    have same : P270L8678S0O0.box = b := Option.some.inj (sourceP270L8678S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0037.rowP270L8678S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0037
