import Cloud.Route.Crop.AppliedLinksPart0270Block0074
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0074
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,27131,27,0),P270L27131S27O0.box),((270,27131,28,0),P270L27131S28O0.box),((270,27131,29,0),P270L27131S29O0.box),((270,27131,30,0),P270L27131S30O0.box),((270,27131,31,0),P270L27131S31O0.box),((270,27131,32,0),P270L27131S32O0.box),((270,27131,33,0),P270L27131S33O0.box),((270,27131,34,0),P270L27131S34O0.box),((270,27131,35,0),P270L27131S35O0.box),((270,27131,36,0),P270L27131S36O0.box),((270,27201,0,0),P270L27201S0O0.box),((270,27201,1,0),P270L27201S1O0.box),((270,27202,0,0),P270L27202S0O0.box),((270,27202,1,0),P270L27202S1O0.box),((270,27520,2,0),P270L27520S2O0.box),((270,27520,5,0),P270L27520S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L27131S27O0 : source (270,27131,27,0) = some P270L27131S27O0.box := by decide +kernel
theorem sourceP270L27131S28O0 : source (270,27131,28,0) = some P270L27131S28O0.box := by decide +kernel
theorem sourceP270L27131S29O0 : source (270,27131,29,0) = some P270L27131S29O0.box := by decide +kernel
theorem sourceP270L27131S30O0 : source (270,27131,30,0) = some P270L27131S30O0.box := by decide +kernel
theorem sourceP270L27131S31O0 : source (270,27131,31,0) = some P270L27131S31O0.box := by decide +kernel
theorem sourceP270L27131S32O0 : source (270,27131,32,0) = some P270L27131S32O0.box := by decide +kernel
theorem sourceP270L27131S33O0 : source (270,27131,33,0) = some P270L27131S33O0.box := by decide +kernel
theorem sourceP270L27131S34O0 : source (270,27131,34,0) = some P270L27131S34O0.box := by decide +kernel
theorem sourceP270L27131S35O0 : source (270,27131,35,0) = some P270L27131S35O0.box := by decide +kernel
theorem sourceP270L27131S36O0 : source (270,27131,36,0) = some P270L27131S36O0.box := by decide +kernel
theorem sourceP270L27201S0O0 : source (270,27201,0,0) = some P270L27201S0O0.box := by decide +kernel
theorem sourceP270L27201S1O0 : source (270,27201,1,0) = some P270L27201S1O0.box := by decide +kernel
theorem sourceP270L27202S0O0 : source (270,27202,0,0) = some P270L27202S0O0.box := by decide +kernel
theorem sourceP270L27202S1O0 : source (270,27202,1,0) = some P270L27202S1O0.box := by decide +kernel
theorem sourceP270L27520S2O0 : source (270,27520,2,0) = some P270L27520S2O0.box := by decide +kernel
theorem sourceP270L27520S5O0 : source (270,27520,5,0) = some P270L27520S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,27131,27,0) ∨ k = (270,27131,28,0) ∨ k = (270,27131,29,0) ∨ k = (270,27131,30,0) ∨ k = (270,27131,31,0) ∨ k = (270,27131,32,0) ∨ k = (270,27131,33,0) ∨ k = (270,27131,34,0) ∨ k = (270,27131,35,0) ∨ k = (270,27131,36,0) ∨ k = (270,27201,0,0) ∨ k = (270,27201,1,0) ∨ k = (270,27202,0,0) ∨ k = (270,27202,1,0) ∨ k = (270,27520,2,0) ∨ k = (270,27520,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L27131S27O0.box = b := Option.some.inj (sourceP270L27131S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0074.rowP270L27131S27O0 p w inside
  · subst k
    have same : P270L27131S28O0.box = b := Option.some.inj (sourceP270L27131S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0074.rowP270L27131S28O0 p w inside
  · subst k
    have same : P270L27131S29O0.box = b := Option.some.inj (sourceP270L27131S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0074.rowP270L27131S29O0 p w inside
  · subst k
    have same : P270L27131S30O0.box = b := Option.some.inj (sourceP270L27131S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0074.rowP270L27131S30O0 p w inside
  · subst k
    have same : P270L27131S31O0.box = b := Option.some.inj (sourceP270L27131S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0074.rowP270L27131S31O0 p w inside
  · subst k
    have same : P270L27131S32O0.box = b := Option.some.inj (sourceP270L27131S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0074.rowP270L27131S32O0 p w inside
  · subst k
    have same : P270L27131S33O0.box = b := Option.some.inj (sourceP270L27131S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0074.rowP270L27131S33O0 p w inside
  · subst k
    have same : P270L27131S34O0.box = b := Option.some.inj (sourceP270L27131S34O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0074.rowP270L27131S34O0 p w inside
  · subst k
    have same : P270L27131S35O0.box = b := Option.some.inj (sourceP270L27131S35O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0074.rowP270L27131S35O0 p w inside
  · subst k
    have same : P270L27131S36O0.box = b := Option.some.inj (sourceP270L27131S36O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0074.rowP270L27131S36O0 p w inside
  · subst k
    have same : P270L27201S0O0.box = b := Option.some.inj (sourceP270L27201S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0074.rowP270L27201S0O0 p w inside
  · subst k
    have same : P270L27201S1O0.box = b := Option.some.inj (sourceP270L27201S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0074.rowP270L27201S1O0 p w inside
  · subst k
    have same : P270L27202S0O0.box = b := Option.some.inj (sourceP270L27202S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0074.rowP270L27202S0O0 p w inside
  · subst k
    have same : P270L27202S1O0.box = b := Option.some.inj (sourceP270L27202S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0074.rowP270L27202S1O0 p w inside
  · subst k
    have same : P270L27520S2O0.box = b := Option.some.inj (sourceP270L27520S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0074.rowP270L27520S2O0 p w inside
  · subst k
    have same : P270L27520S5O0.box = b := Option.some.inj (sourceP270L27520S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0074.rowP270L27520S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0074
