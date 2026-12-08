import Cloud.Route.Crop.AppliedLinksPart0625Block0015
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0015
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,2366,0,0),P625L2366S0O0.box),((625,2366,4,0),P625L2366S4O0.box),((625,2366,5,0),P625L2366S5O0.box),((625,2398,1,0),P625L2398S1O0.box),((625,2398,5,0),P625L2398S5O0.box),((625,2398,6,0),P625L2398S6O0.box),((625,2398,7,0),P625L2398S7O0.box),((625,2450,2,0),P625L2450S2O0.box),((625,2458,0,0),P625L2458S0O0.box),((625,2458,1,0),P625L2458S1O0.box),((625,2458,2,0),P625L2458S2O0.box),((625,2458,3,0),P625L2458S3O0.box),((625,2458,4,0),P625L2458S4O0.box),((625,2458,5,0),P625L2458S5O0.box),((625,2458,6,0),P625L2458S6O0.box),((625,2458,7,0),P625L2458S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L2366S0O0 : source (625,2366,0,0) = some P625L2366S0O0.box := by decide +kernel
theorem sourceP625L2366S4O0 : source (625,2366,4,0) = some P625L2366S4O0.box := by decide +kernel
theorem sourceP625L2366S5O0 : source (625,2366,5,0) = some P625L2366S5O0.box := by decide +kernel
theorem sourceP625L2398S1O0 : source (625,2398,1,0) = some P625L2398S1O0.box := by decide +kernel
theorem sourceP625L2398S5O0 : source (625,2398,5,0) = some P625L2398S5O0.box := by decide +kernel
theorem sourceP625L2398S6O0 : source (625,2398,6,0) = some P625L2398S6O0.box := by decide +kernel
theorem sourceP625L2398S7O0 : source (625,2398,7,0) = some P625L2398S7O0.box := by decide +kernel
theorem sourceP625L2450S2O0 : source (625,2450,2,0) = some P625L2450S2O0.box := by decide +kernel
theorem sourceP625L2458S0O0 : source (625,2458,0,0) = some P625L2458S0O0.box := by decide +kernel
theorem sourceP625L2458S1O0 : source (625,2458,1,0) = some P625L2458S1O0.box := by decide +kernel
theorem sourceP625L2458S2O0 : source (625,2458,2,0) = some P625L2458S2O0.box := by decide +kernel
theorem sourceP625L2458S3O0 : source (625,2458,3,0) = some P625L2458S3O0.box := by decide +kernel
theorem sourceP625L2458S4O0 : source (625,2458,4,0) = some P625L2458S4O0.box := by decide +kernel
theorem sourceP625L2458S5O0 : source (625,2458,5,0) = some P625L2458S5O0.box := by decide +kernel
theorem sourceP625L2458S6O0 : source (625,2458,6,0) = some P625L2458S6O0.box := by decide +kernel
theorem sourceP625L2458S7O0 : source (625,2458,7,0) = some P625L2458S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,2366,0,0) ∨ k = (625,2366,4,0) ∨ k = (625,2366,5,0) ∨ k = (625,2398,1,0) ∨ k = (625,2398,5,0) ∨ k = (625,2398,6,0) ∨ k = (625,2398,7,0) ∨ k = (625,2450,2,0) ∨ k = (625,2458,0,0) ∨ k = (625,2458,1,0) ∨ k = (625,2458,2,0) ∨ k = (625,2458,3,0) ∨ k = (625,2458,4,0) ∨ k = (625,2458,5,0) ∨ k = (625,2458,6,0) ∨ k = (625,2458,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L2366S0O0.box = b := Option.some.inj (sourceP625L2366S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0015.rowP625L2366S0O0 p w inside
  · subst k
    have same : P625L2366S4O0.box = b := Option.some.inj (sourceP625L2366S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0015.rowP625L2366S4O0 p w inside
  · subst k
    have same : P625L2366S5O0.box = b := Option.some.inj (sourceP625L2366S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0015.rowP625L2366S5O0 p w inside
  · subst k
    have same : P625L2398S1O0.box = b := Option.some.inj (sourceP625L2398S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0015.rowP625L2398S1O0 p w inside
  · subst k
    have same : P625L2398S5O0.box = b := Option.some.inj (sourceP625L2398S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0015.rowP625L2398S5O0 p w inside
  · subst k
    have same : P625L2398S6O0.box = b := Option.some.inj (sourceP625L2398S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0015.rowP625L2398S6O0 p w inside
  · subst k
    have same : P625L2398S7O0.box = b := Option.some.inj (sourceP625L2398S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0015.rowP625L2398S7O0 p w inside
  · subst k
    have same : P625L2450S2O0.box = b := Option.some.inj (sourceP625L2450S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0015.rowP625L2450S2O0 p w inside
  · subst k
    have same : P625L2458S0O0.box = b := Option.some.inj (sourceP625L2458S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0015.rowP625L2458S0O0 p w inside
  · subst k
    have same : P625L2458S1O0.box = b := Option.some.inj (sourceP625L2458S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0015.rowP625L2458S1O0 p w inside
  · subst k
    have same : P625L2458S2O0.box = b := Option.some.inj (sourceP625L2458S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0015.rowP625L2458S2O0 p w inside
  · subst k
    have same : P625L2458S3O0.box = b := Option.some.inj (sourceP625L2458S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0015.rowP625L2458S3O0 p w inside
  · subst k
    have same : P625L2458S4O0.box = b := Option.some.inj (sourceP625L2458S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0015.rowP625L2458S4O0 p w inside
  · subst k
    have same : P625L2458S5O0.box = b := Option.some.inj (sourceP625L2458S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0015.rowP625L2458S5O0 p w inside
  · subst k
    have same : P625L2458S6O0.box = b := Option.some.inj (sourceP625L2458S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0015.rowP625L2458S6O0 p w inside
  · subst k
    have same : P625L2458S7O0.box = b := Option.some.inj (sourceP625L2458S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0015.rowP625L2458S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0015
