import Cloud.Route.Crop.AppliedLinksPart0270Block0064
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0064
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,19874,0,0),P270L19874S0O0.box),((270,19874,1,0),P270L19874S1O0.box),((270,19885,1,0),P270L19885S1O0.box),((270,19988,0,0),P270L19988S0O0.box),((270,20104,0,0),P270L20104S0O0.box),((270,20104,1,0),P270L20104S1O0.box),((270,20148,1,0),P270L20148S1O0.box),((270,20154,4,0),P270L20154S4O0.box),((270,20194,1,0),P270L20194S1O0.box),((270,20194,2,0),P270L20194S2O0.box),((270,20194,3,0),P270L20194S3O0.box),((270,20194,4,0),P270L20194S4O0.box),((270,20194,5,0),P270L20194S5O0.box),((270,20211,0,0),P270L20211S0O0.box),((270,20211,1,0),P270L20211S1O0.box),((270,20211,2,0),P270L20211S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L19874S0O0 : source (270,19874,0,0) = some P270L19874S0O0.box := by decide +kernel
theorem sourceP270L19874S1O0 : source (270,19874,1,0) = some P270L19874S1O0.box := by decide +kernel
theorem sourceP270L19885S1O0 : source (270,19885,1,0) = some P270L19885S1O0.box := by decide +kernel
theorem sourceP270L19988S0O0 : source (270,19988,0,0) = some P270L19988S0O0.box := by decide +kernel
theorem sourceP270L20104S0O0 : source (270,20104,0,0) = some P270L20104S0O0.box := by decide +kernel
theorem sourceP270L20104S1O0 : source (270,20104,1,0) = some P270L20104S1O0.box := by decide +kernel
theorem sourceP270L20148S1O0 : source (270,20148,1,0) = some P270L20148S1O0.box := by decide +kernel
theorem sourceP270L20154S4O0 : source (270,20154,4,0) = some P270L20154S4O0.box := by decide +kernel
theorem sourceP270L20194S1O0 : source (270,20194,1,0) = some P270L20194S1O0.box := by decide +kernel
theorem sourceP270L20194S2O0 : source (270,20194,2,0) = some P270L20194S2O0.box := by decide +kernel
theorem sourceP270L20194S3O0 : source (270,20194,3,0) = some P270L20194S3O0.box := by decide +kernel
theorem sourceP270L20194S4O0 : source (270,20194,4,0) = some P270L20194S4O0.box := by decide +kernel
theorem sourceP270L20194S5O0 : source (270,20194,5,0) = some P270L20194S5O0.box := by decide +kernel
theorem sourceP270L20211S0O0 : source (270,20211,0,0) = some P270L20211S0O0.box := by decide +kernel
theorem sourceP270L20211S1O0 : source (270,20211,1,0) = some P270L20211S1O0.box := by decide +kernel
theorem sourceP270L20211S2O0 : source (270,20211,2,0) = some P270L20211S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,19874,0,0) ∨ k = (270,19874,1,0) ∨ k = (270,19885,1,0) ∨ k = (270,19988,0,0) ∨ k = (270,20104,0,0) ∨ k = (270,20104,1,0) ∨ k = (270,20148,1,0) ∨ k = (270,20154,4,0) ∨ k = (270,20194,1,0) ∨ k = (270,20194,2,0) ∨ k = (270,20194,3,0) ∨ k = (270,20194,4,0) ∨ k = (270,20194,5,0) ∨ k = (270,20211,0,0) ∨ k = (270,20211,1,0) ∨ k = (270,20211,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L19874S0O0.box = b := Option.some.inj (sourceP270L19874S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0064.rowP270L19874S0O0 p w inside
  · subst k
    have same : P270L19874S1O0.box = b := Option.some.inj (sourceP270L19874S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0064.rowP270L19874S1O0 p w inside
  · subst k
    have same : P270L19885S1O0.box = b := Option.some.inj (sourceP270L19885S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0064.rowP270L19885S1O0 p w inside
  · subst k
    have same : P270L19988S0O0.box = b := Option.some.inj (sourceP270L19988S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0064.rowP270L19988S0O0 p w inside
  · subst k
    have same : P270L20104S0O0.box = b := Option.some.inj (sourceP270L20104S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0064.rowP270L20104S0O0 p w inside
  · subst k
    have same : P270L20104S1O0.box = b := Option.some.inj (sourceP270L20104S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0064.rowP270L20104S1O0 p w inside
  · subst k
    have same : P270L20148S1O0.box = b := Option.some.inj (sourceP270L20148S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0064.rowP270L20148S1O0 p w inside
  · subst k
    have same : P270L20154S4O0.box = b := Option.some.inj (sourceP270L20154S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0064.rowP270L20154S4O0 p w inside
  · subst k
    have same : P270L20194S1O0.box = b := Option.some.inj (sourceP270L20194S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0064.rowP270L20194S1O0 p w inside
  · subst k
    have same : P270L20194S2O0.box = b := Option.some.inj (sourceP270L20194S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0064.rowP270L20194S2O0 p w inside
  · subst k
    have same : P270L20194S3O0.box = b := Option.some.inj (sourceP270L20194S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0064.rowP270L20194S3O0 p w inside
  · subst k
    have same : P270L20194S4O0.box = b := Option.some.inj (sourceP270L20194S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0064.rowP270L20194S4O0 p w inside
  · subst k
    have same : P270L20194S5O0.box = b := Option.some.inj (sourceP270L20194S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0064.rowP270L20194S5O0 p w inside
  · subst k
    have same : P270L20211S0O0.box = b := Option.some.inj (sourceP270L20211S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0064.rowP270L20211S0O0 p w inside
  · subst k
    have same : P270L20211S1O0.box = b := Option.some.inj (sourceP270L20211S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0064.rowP270L20211S1O0 p w inside
  · subst k
    have same : P270L20211S2O0.box = b := Option.some.inj (sourceP270L20211S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0064.rowP270L20211S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0064
