import Cloud.Route.Crop.AppliedLinksPart0270Block0055
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0055
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,15888,28,0),P270L15888S28O0.box),((270,15888,29,0),P270L15888S29O0.box),((270,15888,37,0),P270L15888S37O0.box),((270,15888,38,0),P270L15888S38O0.box),((270,15888,39,0),P270L15888S39O0.box),((270,15888,40,0),P270L15888S40O0.box),((270,15888,41,0),P270L15888S41O0.box),((270,16040,0,0),P270L16040S0O0.box),((270,16040,1,0),P270L16040S1O0.box),((270,16040,3,0),P270L16040S3O0.box),((270,16156,0,0),P270L16156S0O0.box),((270,17289,1,0),P270L17289S1O0.box),((270,17289,2,0),P270L17289S2O0.box),((270,17289,3,0),P270L17289S3O0.box),((270,17294,2,0),P270L17294S2O0.box),((270,17301,0,0),P270L17301S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L15888S28O0 : source (270,15888,28,0) = some P270L15888S28O0.box := by decide +kernel
theorem sourceP270L15888S29O0 : source (270,15888,29,0) = some P270L15888S29O0.box := by decide +kernel
theorem sourceP270L15888S37O0 : source (270,15888,37,0) = some P270L15888S37O0.box := by decide +kernel
theorem sourceP270L15888S38O0 : source (270,15888,38,0) = some P270L15888S38O0.box := by decide +kernel
theorem sourceP270L15888S39O0 : source (270,15888,39,0) = some P270L15888S39O0.box := by decide +kernel
theorem sourceP270L15888S40O0 : source (270,15888,40,0) = some P270L15888S40O0.box := by decide +kernel
theorem sourceP270L15888S41O0 : source (270,15888,41,0) = some P270L15888S41O0.box := by decide +kernel
theorem sourceP270L16040S0O0 : source (270,16040,0,0) = some P270L16040S0O0.box := by decide +kernel
theorem sourceP270L16040S1O0 : source (270,16040,1,0) = some P270L16040S1O0.box := by decide +kernel
theorem sourceP270L16040S3O0 : source (270,16040,3,0) = some P270L16040S3O0.box := by decide +kernel
theorem sourceP270L16156S0O0 : source (270,16156,0,0) = some P270L16156S0O0.box := by decide +kernel
theorem sourceP270L17289S1O0 : source (270,17289,1,0) = some P270L17289S1O0.box := by decide +kernel
theorem sourceP270L17289S2O0 : source (270,17289,2,0) = some P270L17289S2O0.box := by decide +kernel
theorem sourceP270L17289S3O0 : source (270,17289,3,0) = some P270L17289S3O0.box := by decide +kernel
theorem sourceP270L17294S2O0 : source (270,17294,2,0) = some P270L17294S2O0.box := by decide +kernel
theorem sourceP270L17301S0O0 : source (270,17301,0,0) = some P270L17301S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,15888,28,0) ∨ k = (270,15888,29,0) ∨ k = (270,15888,37,0) ∨ k = (270,15888,38,0) ∨ k = (270,15888,39,0) ∨ k = (270,15888,40,0) ∨ k = (270,15888,41,0) ∨ k = (270,16040,0,0) ∨ k = (270,16040,1,0) ∨ k = (270,16040,3,0) ∨ k = (270,16156,0,0) ∨ k = (270,17289,1,0) ∨ k = (270,17289,2,0) ∨ k = (270,17289,3,0) ∨ k = (270,17294,2,0) ∨ k = (270,17301,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L15888S28O0.box = b := Option.some.inj (sourceP270L15888S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0055.rowP270L15888S28O0 p w inside
  · subst k
    have same : P270L15888S29O0.box = b := Option.some.inj (sourceP270L15888S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0055.rowP270L15888S29O0 p w inside
  · subst k
    have same : P270L15888S37O0.box = b := Option.some.inj (sourceP270L15888S37O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0055.rowP270L15888S37O0 p w inside
  · subst k
    have same : P270L15888S38O0.box = b := Option.some.inj (sourceP270L15888S38O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0055.rowP270L15888S38O0 p w inside
  · subst k
    have same : P270L15888S39O0.box = b := Option.some.inj (sourceP270L15888S39O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0055.rowP270L15888S39O0 p w inside
  · subst k
    have same : P270L15888S40O0.box = b := Option.some.inj (sourceP270L15888S40O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0055.rowP270L15888S40O0 p w inside
  · subst k
    have same : P270L15888S41O0.box = b := Option.some.inj (sourceP270L15888S41O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0055.rowP270L15888S41O0 p w inside
  · subst k
    have same : P270L16040S0O0.box = b := Option.some.inj (sourceP270L16040S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0055.rowP270L16040S0O0 p w inside
  · subst k
    have same : P270L16040S1O0.box = b := Option.some.inj (sourceP270L16040S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0055.rowP270L16040S1O0 p w inside
  · subst k
    have same : P270L16040S3O0.box = b := Option.some.inj (sourceP270L16040S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0055.rowP270L16040S3O0 p w inside
  · subst k
    have same : P270L16156S0O0.box = b := Option.some.inj (sourceP270L16156S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0055.rowP270L16156S0O0 p w inside
  · subst k
    have same : P270L17289S1O0.box = b := Option.some.inj (sourceP270L17289S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0055.rowP270L17289S1O0 p w inside
  · subst k
    have same : P270L17289S2O0.box = b := Option.some.inj (sourceP270L17289S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0055.rowP270L17289S2O0 p w inside
  · subst k
    have same : P270L17289S3O0.box = b := Option.some.inj (sourceP270L17289S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0055.rowP270L17289S3O0 p w inside
  · subst k
    have same : P270L17294S2O0.box = b := Option.some.inj (sourceP270L17294S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0055.rowP270L17294S2O0 p w inside
  · subst k
    have same : P270L17301S0O0.box = b := Option.some.inj (sourceP270L17301S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0055.rowP270L17301S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0055
