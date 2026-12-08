import Cloud.Route.Crop.AppliedLinksPart0270Block0067
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0067
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,21414,3,0),P270L21414S3O0.box),((270,21418,1,0),P270L21418S1O0.box),((270,21431,3,0),P270L21431S3O0.box),((270,21432,4,0),P270L21432S4O0.box),((270,21433,0,0),P270L21433S0O0.box),((270,21433,1,0),P270L21433S1O0.box),((270,21433,2,0),P270L21433S2O0.box),((270,21433,8,0),P270L21433S8O0.box),((270,21607,0,0),P270L21607S0O0.box),((270,21607,1,0),P270L21607S1O0.box),((270,21607,2,0),P270L21607S2O0.box),((270,21607,3,0),P270L21607S3O0.box),((270,21664,0,0),P270L21664S0O0.box),((270,21721,0,0),P270L21721S0O0.box),((270,21809,0,0),P270L21809S0O0.box),((270,21906,8,0),P270L21906S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L21414S3O0 : source (270,21414,3,0) = some P270L21414S3O0.box := by decide +kernel
theorem sourceP270L21418S1O0 : source (270,21418,1,0) = some P270L21418S1O0.box := by decide +kernel
theorem sourceP270L21431S3O0 : source (270,21431,3,0) = some P270L21431S3O0.box := by decide +kernel
theorem sourceP270L21432S4O0 : source (270,21432,4,0) = some P270L21432S4O0.box := by decide +kernel
theorem sourceP270L21433S0O0 : source (270,21433,0,0) = some P270L21433S0O0.box := by decide +kernel
theorem sourceP270L21433S1O0 : source (270,21433,1,0) = some P270L21433S1O0.box := by decide +kernel
theorem sourceP270L21433S2O0 : source (270,21433,2,0) = some P270L21433S2O0.box := by decide +kernel
theorem sourceP270L21433S8O0 : source (270,21433,8,0) = some P270L21433S8O0.box := by decide +kernel
theorem sourceP270L21607S0O0 : source (270,21607,0,0) = some P270L21607S0O0.box := by decide +kernel
theorem sourceP270L21607S1O0 : source (270,21607,1,0) = some P270L21607S1O0.box := by decide +kernel
theorem sourceP270L21607S2O0 : source (270,21607,2,0) = some P270L21607S2O0.box := by decide +kernel
theorem sourceP270L21607S3O0 : source (270,21607,3,0) = some P270L21607S3O0.box := by decide +kernel
theorem sourceP270L21664S0O0 : source (270,21664,0,0) = some P270L21664S0O0.box := by decide +kernel
theorem sourceP270L21721S0O0 : source (270,21721,0,0) = some P270L21721S0O0.box := by decide +kernel
theorem sourceP270L21809S0O0 : source (270,21809,0,0) = some P270L21809S0O0.box := by decide +kernel
theorem sourceP270L21906S8O0 : source (270,21906,8,0) = some P270L21906S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,21414,3,0) ∨ k = (270,21418,1,0) ∨ k = (270,21431,3,0) ∨ k = (270,21432,4,0) ∨ k = (270,21433,0,0) ∨ k = (270,21433,1,0) ∨ k = (270,21433,2,0) ∨ k = (270,21433,8,0) ∨ k = (270,21607,0,0) ∨ k = (270,21607,1,0) ∨ k = (270,21607,2,0) ∨ k = (270,21607,3,0) ∨ k = (270,21664,0,0) ∨ k = (270,21721,0,0) ∨ k = (270,21809,0,0) ∨ k = (270,21906,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L21414S3O0.box = b := Option.some.inj (sourceP270L21414S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0067.rowP270L21414S3O0 p w inside
  · subst k
    have same : P270L21418S1O0.box = b := Option.some.inj (sourceP270L21418S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0067.rowP270L21418S1O0 p w inside
  · subst k
    have same : P270L21431S3O0.box = b := Option.some.inj (sourceP270L21431S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0067.rowP270L21431S3O0 p w inside
  · subst k
    have same : P270L21432S4O0.box = b := Option.some.inj (sourceP270L21432S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0067.rowP270L21432S4O0 p w inside
  · subst k
    have same : P270L21433S0O0.box = b := Option.some.inj (sourceP270L21433S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0067.rowP270L21433S0O0 p w inside
  · subst k
    have same : P270L21433S1O0.box = b := Option.some.inj (sourceP270L21433S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0067.rowP270L21433S1O0 p w inside
  · subst k
    have same : P270L21433S2O0.box = b := Option.some.inj (sourceP270L21433S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0067.rowP270L21433S2O0 p w inside
  · subst k
    have same : P270L21433S8O0.box = b := Option.some.inj (sourceP270L21433S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0067.rowP270L21433S8O0 p w inside
  · subst k
    have same : P270L21607S0O0.box = b := Option.some.inj (sourceP270L21607S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0067.rowP270L21607S0O0 p w inside
  · subst k
    have same : P270L21607S1O0.box = b := Option.some.inj (sourceP270L21607S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0067.rowP270L21607S1O0 p w inside
  · subst k
    have same : P270L21607S2O0.box = b := Option.some.inj (sourceP270L21607S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0067.rowP270L21607S2O0 p w inside
  · subst k
    have same : P270L21607S3O0.box = b := Option.some.inj (sourceP270L21607S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0067.rowP270L21607S3O0 p w inside
  · subst k
    have same : P270L21664S0O0.box = b := Option.some.inj (sourceP270L21664S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0067.rowP270L21664S0O0 p w inside
  · subst k
    have same : P270L21721S0O0.box = b := Option.some.inj (sourceP270L21721S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0067.rowP270L21721S0O0 p w inside
  · subst k
    have same : P270L21809S0O0.box = b := Option.some.inj (sourceP270L21809S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0067.rowP270L21809S0O0 p w inside
  · subst k
    have same : P270L21906S8O0.box = b := Option.some.inj (sourceP270L21906S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0067.rowP270L21906S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0067
