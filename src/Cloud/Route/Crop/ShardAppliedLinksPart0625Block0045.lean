import Cloud.Route.Crop.AppliedLinksPart0625Block0045
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0045
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,6738,2,0),P625L6738S2O0.box),((625,6803,3,0),P625L6803S3O0.box),((625,6803,4,0),P625L6803S4O0.box),((625,7196,0,0),P625L7196S0O0.box),((625,7196,1,0),P625L7196S1O0.box),((625,7333,0,0),P625L7333S0O0.box),((625,7585,0,0),P625L7585S0O0.box),((625,7585,1,0),P625L7585S1O0.box),((625,7585,2,0),P625L7585S2O0.box),((625,7602,0,0),P625L7602S0O0.box),((625,7602,1,0),P625L7602S1O0.box),((625,7602,2,0),P625L7602S2O0.box),((625,7609,0,0),P625L7609S0O0.box),((625,7609,4,0),P625L7609S4O0.box),((625,7609,5,0),P625L7609S5O0.box),((625,7609,16,0),P625L7609S16O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L6738S2O0 : source (625,6738,2,0) = some P625L6738S2O0.box := by decide +kernel
theorem sourceP625L6803S3O0 : source (625,6803,3,0) = some P625L6803S3O0.box := by decide +kernel
theorem sourceP625L6803S4O0 : source (625,6803,4,0) = some P625L6803S4O0.box := by decide +kernel
theorem sourceP625L7196S0O0 : source (625,7196,0,0) = some P625L7196S0O0.box := by decide +kernel
theorem sourceP625L7196S1O0 : source (625,7196,1,0) = some P625L7196S1O0.box := by decide +kernel
theorem sourceP625L7333S0O0 : source (625,7333,0,0) = some P625L7333S0O0.box := by decide +kernel
theorem sourceP625L7585S0O0 : source (625,7585,0,0) = some P625L7585S0O0.box := by decide +kernel
theorem sourceP625L7585S1O0 : source (625,7585,1,0) = some P625L7585S1O0.box := by decide +kernel
theorem sourceP625L7585S2O0 : source (625,7585,2,0) = some P625L7585S2O0.box := by decide +kernel
theorem sourceP625L7602S0O0 : source (625,7602,0,0) = some P625L7602S0O0.box := by decide +kernel
theorem sourceP625L7602S1O0 : source (625,7602,1,0) = some P625L7602S1O0.box := by decide +kernel
theorem sourceP625L7602S2O0 : source (625,7602,2,0) = some P625L7602S2O0.box := by decide +kernel
theorem sourceP625L7609S0O0 : source (625,7609,0,0) = some P625L7609S0O0.box := by decide +kernel
theorem sourceP625L7609S4O0 : source (625,7609,4,0) = some P625L7609S4O0.box := by decide +kernel
theorem sourceP625L7609S5O0 : source (625,7609,5,0) = some P625L7609S5O0.box := by decide +kernel
theorem sourceP625L7609S16O0 : source (625,7609,16,0) = some P625L7609S16O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,6738,2,0) ∨ k = (625,6803,3,0) ∨ k = (625,6803,4,0) ∨ k = (625,7196,0,0) ∨ k = (625,7196,1,0) ∨ k = (625,7333,0,0) ∨ k = (625,7585,0,0) ∨ k = (625,7585,1,0) ∨ k = (625,7585,2,0) ∨ k = (625,7602,0,0) ∨ k = (625,7602,1,0) ∨ k = (625,7602,2,0) ∨ k = (625,7609,0,0) ∨ k = (625,7609,4,0) ∨ k = (625,7609,5,0) ∨ k = (625,7609,16,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L6738S2O0.box = b := Option.some.inj (sourceP625L6738S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0045.rowP625L6738S2O0 p w inside
  · subst k
    have same : P625L6803S3O0.box = b := Option.some.inj (sourceP625L6803S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0045.rowP625L6803S3O0 p w inside
  · subst k
    have same : P625L6803S4O0.box = b := Option.some.inj (sourceP625L6803S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0045.rowP625L6803S4O0 p w inside
  · subst k
    have same : P625L7196S0O0.box = b := Option.some.inj (sourceP625L7196S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0045.rowP625L7196S0O0 p w inside
  · subst k
    have same : P625L7196S1O0.box = b := Option.some.inj (sourceP625L7196S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0045.rowP625L7196S1O0 p w inside
  · subst k
    have same : P625L7333S0O0.box = b := Option.some.inj (sourceP625L7333S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0045.rowP625L7333S0O0 p w inside
  · subst k
    have same : P625L7585S0O0.box = b := Option.some.inj (sourceP625L7585S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0045.rowP625L7585S0O0 p w inside
  · subst k
    have same : P625L7585S1O0.box = b := Option.some.inj (sourceP625L7585S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0045.rowP625L7585S1O0 p w inside
  · subst k
    have same : P625L7585S2O0.box = b := Option.some.inj (sourceP625L7585S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0045.rowP625L7585S2O0 p w inside
  · subst k
    have same : P625L7602S0O0.box = b := Option.some.inj (sourceP625L7602S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0045.rowP625L7602S0O0 p w inside
  · subst k
    have same : P625L7602S1O0.box = b := Option.some.inj (sourceP625L7602S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0045.rowP625L7602S1O0 p w inside
  · subst k
    have same : P625L7602S2O0.box = b := Option.some.inj (sourceP625L7602S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0045.rowP625L7602S2O0 p w inside
  · subst k
    have same : P625L7609S0O0.box = b := Option.some.inj (sourceP625L7609S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0045.rowP625L7609S0O0 p w inside
  · subst k
    have same : P625L7609S4O0.box = b := Option.some.inj (sourceP625L7609S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0045.rowP625L7609S4O0 p w inside
  · subst k
    have same : P625L7609S5O0.box = b := Option.some.inj (sourceP625L7609S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0045.rowP625L7609S5O0 p w inside
  · subst k
    have same : P625L7609S16O0.box = b := Option.some.inj (sourceP625L7609S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0045.rowP625L7609S16O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0045
