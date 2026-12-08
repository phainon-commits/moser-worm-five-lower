import Cloud.Route.Crop.AppliedLinksPart0625Block0049
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0049
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,8095,0,0),P625L8095S0O0.box),((625,8095,1,0),P625L8095S1O0.box),((625,8101,0,0),P625L8101S0O0.box),((625,8101,1,0),P625L8101S1O0.box),((625,8129,2,0),P625L8129S2O0.box),((625,8129,4,0),P625L8129S4O0.box),((625,8147,0,0),P625L8147S0O0.box),((625,8147,1,0),P625L8147S1O0.box),((625,8147,2,0),P625L8147S2O0.box),((625,8213,0,0),P625L8213S0O0.box),((625,8213,1,0),P625L8213S1O0.box),((625,8213,2,0),P625L8213S2O0.box),((625,8213,3,0),P625L8213S3O0.box),((625,8220,0,0),P625L8220S0O0.box),((625,8220,1,0),P625L8220S1O0.box),((625,8279,1,0),P625L8279S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L8095S0O0 : source (625,8095,0,0) = some P625L8095S0O0.box := by decide +kernel
theorem sourceP625L8095S1O0 : source (625,8095,1,0) = some P625L8095S1O0.box := by decide +kernel
theorem sourceP625L8101S0O0 : source (625,8101,0,0) = some P625L8101S0O0.box := by decide +kernel
theorem sourceP625L8101S1O0 : source (625,8101,1,0) = some P625L8101S1O0.box := by decide +kernel
theorem sourceP625L8129S2O0 : source (625,8129,2,0) = some P625L8129S2O0.box := by decide +kernel
theorem sourceP625L8129S4O0 : source (625,8129,4,0) = some P625L8129S4O0.box := by decide +kernel
theorem sourceP625L8147S0O0 : source (625,8147,0,0) = some P625L8147S0O0.box := by decide +kernel
theorem sourceP625L8147S1O0 : source (625,8147,1,0) = some P625L8147S1O0.box := by decide +kernel
theorem sourceP625L8147S2O0 : source (625,8147,2,0) = some P625L8147S2O0.box := by decide +kernel
theorem sourceP625L8213S0O0 : source (625,8213,0,0) = some P625L8213S0O0.box := by decide +kernel
theorem sourceP625L8213S1O0 : source (625,8213,1,0) = some P625L8213S1O0.box := by decide +kernel
theorem sourceP625L8213S2O0 : source (625,8213,2,0) = some P625L8213S2O0.box := by decide +kernel
theorem sourceP625L8213S3O0 : source (625,8213,3,0) = some P625L8213S3O0.box := by decide +kernel
theorem sourceP625L8220S0O0 : source (625,8220,0,0) = some P625L8220S0O0.box := by decide +kernel
theorem sourceP625L8220S1O0 : source (625,8220,1,0) = some P625L8220S1O0.box := by decide +kernel
theorem sourceP625L8279S1O0 : source (625,8279,1,0) = some P625L8279S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,8095,0,0) ∨ k = (625,8095,1,0) ∨ k = (625,8101,0,0) ∨ k = (625,8101,1,0) ∨ k = (625,8129,2,0) ∨ k = (625,8129,4,0) ∨ k = (625,8147,0,0) ∨ k = (625,8147,1,0) ∨ k = (625,8147,2,0) ∨ k = (625,8213,0,0) ∨ k = (625,8213,1,0) ∨ k = (625,8213,2,0) ∨ k = (625,8213,3,0) ∨ k = (625,8220,0,0) ∨ k = (625,8220,1,0) ∨ k = (625,8279,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L8095S0O0.box = b := Option.some.inj (sourceP625L8095S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0049.rowP625L8095S0O0 p w inside
  · subst k
    have same : P625L8095S1O0.box = b := Option.some.inj (sourceP625L8095S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0049.rowP625L8095S1O0 p w inside
  · subst k
    have same : P625L8101S0O0.box = b := Option.some.inj (sourceP625L8101S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0049.rowP625L8101S0O0 p w inside
  · subst k
    have same : P625L8101S1O0.box = b := Option.some.inj (sourceP625L8101S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0049.rowP625L8101S1O0 p w inside
  · subst k
    have same : P625L8129S2O0.box = b := Option.some.inj (sourceP625L8129S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0049.rowP625L8129S2O0 p w inside
  · subst k
    have same : P625L8129S4O0.box = b := Option.some.inj (sourceP625L8129S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0049.rowP625L8129S4O0 p w inside
  · subst k
    have same : P625L8147S0O0.box = b := Option.some.inj (sourceP625L8147S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0049.rowP625L8147S0O0 p w inside
  · subst k
    have same : P625L8147S1O0.box = b := Option.some.inj (sourceP625L8147S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0049.rowP625L8147S1O0 p w inside
  · subst k
    have same : P625L8147S2O0.box = b := Option.some.inj (sourceP625L8147S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0049.rowP625L8147S2O0 p w inside
  · subst k
    have same : P625L8213S0O0.box = b := Option.some.inj (sourceP625L8213S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0049.rowP625L8213S0O0 p w inside
  · subst k
    have same : P625L8213S1O0.box = b := Option.some.inj (sourceP625L8213S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0049.rowP625L8213S1O0 p w inside
  · subst k
    have same : P625L8213S2O0.box = b := Option.some.inj (sourceP625L8213S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0049.rowP625L8213S2O0 p w inside
  · subst k
    have same : P625L8213S3O0.box = b := Option.some.inj (sourceP625L8213S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0049.rowP625L8213S3O0 p w inside
  · subst k
    have same : P625L8220S0O0.box = b := Option.some.inj (sourceP625L8220S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0049.rowP625L8220S0O0 p w inside
  · subst k
    have same : P625L8220S1O0.box = b := Option.some.inj (sourceP625L8220S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0049.rowP625L8220S1O0 p w inside
  · subst k
    have same : P625L8279S1O0.box = b := Option.some.inj (sourceP625L8279S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0049.rowP625L8279S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0049
