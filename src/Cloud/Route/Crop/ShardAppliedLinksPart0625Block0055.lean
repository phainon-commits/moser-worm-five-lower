import Cloud.Route.Crop.AppliedLinksPart0625Block0055
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0055
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,8516,8,0),P625L8516S8O0.box),((625,8516,9,0),P625L8516S9O0.box),((625,8516,10,0),P625L8516S10O0.box),((625,8516,12,0),P625L8516S12O0.box),((625,8519,1,0),P625L8519S1O0.box),((625,8519,2,0),P625L8519S2O0.box),((625,8520,0,0),P625L8520S0O0.box),((625,8520,1,0),P625L8520S1O0.box),((625,8520,2,0),P625L8520S2O0.box),((625,8525,0,0),P625L8525S0O0.box),((625,8525,1,0),P625L8525S1O0.box),((625,8525,2,0),P625L8525S2O0.box),((625,8530,0,0),P625L8530S0O0.box),((625,8530,1,0),P625L8530S1O0.box),((625,8530,3,0),P625L8530S3O0.box),((625,8594,1,0),P625L8594S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L8516S8O0 : source (625,8516,8,0) = some P625L8516S8O0.box := by decide +kernel
theorem sourceP625L8516S9O0 : source (625,8516,9,0) = some P625L8516S9O0.box := by decide +kernel
theorem sourceP625L8516S10O0 : source (625,8516,10,0) = some P625L8516S10O0.box := by decide +kernel
theorem sourceP625L8516S12O0 : source (625,8516,12,0) = some P625L8516S12O0.box := by decide +kernel
theorem sourceP625L8519S1O0 : source (625,8519,1,0) = some P625L8519S1O0.box := by decide +kernel
theorem sourceP625L8519S2O0 : source (625,8519,2,0) = some P625L8519S2O0.box := by decide +kernel
theorem sourceP625L8520S0O0 : source (625,8520,0,0) = some P625L8520S0O0.box := by decide +kernel
theorem sourceP625L8520S1O0 : source (625,8520,1,0) = some P625L8520S1O0.box := by decide +kernel
theorem sourceP625L8520S2O0 : source (625,8520,2,0) = some P625L8520S2O0.box := by decide +kernel
theorem sourceP625L8525S0O0 : source (625,8525,0,0) = some P625L8525S0O0.box := by decide +kernel
theorem sourceP625L8525S1O0 : source (625,8525,1,0) = some P625L8525S1O0.box := by decide +kernel
theorem sourceP625L8525S2O0 : source (625,8525,2,0) = some P625L8525S2O0.box := by decide +kernel
theorem sourceP625L8530S0O0 : source (625,8530,0,0) = some P625L8530S0O0.box := by decide +kernel
theorem sourceP625L8530S1O0 : source (625,8530,1,0) = some P625L8530S1O0.box := by decide +kernel
theorem sourceP625L8530S3O0 : source (625,8530,3,0) = some P625L8530S3O0.box := by decide +kernel
theorem sourceP625L8594S1O0 : source (625,8594,1,0) = some P625L8594S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,8516,8,0) ∨ k = (625,8516,9,0) ∨ k = (625,8516,10,0) ∨ k = (625,8516,12,0) ∨ k = (625,8519,1,0) ∨ k = (625,8519,2,0) ∨ k = (625,8520,0,0) ∨ k = (625,8520,1,0) ∨ k = (625,8520,2,0) ∨ k = (625,8525,0,0) ∨ k = (625,8525,1,0) ∨ k = (625,8525,2,0) ∨ k = (625,8530,0,0) ∨ k = (625,8530,1,0) ∨ k = (625,8530,3,0) ∨ k = (625,8594,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L8516S8O0.box = b := Option.some.inj (sourceP625L8516S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0055.rowP625L8516S8O0 p w inside
  · subst k
    have same : P625L8516S9O0.box = b := Option.some.inj (sourceP625L8516S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0055.rowP625L8516S9O0 p w inside
  · subst k
    have same : P625L8516S10O0.box = b := Option.some.inj (sourceP625L8516S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0055.rowP625L8516S10O0 p w inside
  · subst k
    have same : P625L8516S12O0.box = b := Option.some.inj (sourceP625L8516S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0055.rowP625L8516S12O0 p w inside
  · subst k
    have same : P625L8519S1O0.box = b := Option.some.inj (sourceP625L8519S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0055.rowP625L8519S1O0 p w inside
  · subst k
    have same : P625L8519S2O0.box = b := Option.some.inj (sourceP625L8519S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0055.rowP625L8519S2O0 p w inside
  · subst k
    have same : P625L8520S0O0.box = b := Option.some.inj (sourceP625L8520S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0055.rowP625L8520S0O0 p w inside
  · subst k
    have same : P625L8520S1O0.box = b := Option.some.inj (sourceP625L8520S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0055.rowP625L8520S1O0 p w inside
  · subst k
    have same : P625L8520S2O0.box = b := Option.some.inj (sourceP625L8520S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0055.rowP625L8520S2O0 p w inside
  · subst k
    have same : P625L8525S0O0.box = b := Option.some.inj (sourceP625L8525S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0055.rowP625L8525S0O0 p w inside
  · subst k
    have same : P625L8525S1O0.box = b := Option.some.inj (sourceP625L8525S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0055.rowP625L8525S1O0 p w inside
  · subst k
    have same : P625L8525S2O0.box = b := Option.some.inj (sourceP625L8525S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0055.rowP625L8525S2O0 p w inside
  · subst k
    have same : P625L8530S0O0.box = b := Option.some.inj (sourceP625L8530S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0055.rowP625L8530S0O0 p w inside
  · subst k
    have same : P625L8530S1O0.box = b := Option.some.inj (sourceP625L8530S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0055.rowP625L8530S1O0 p w inside
  · subst k
    have same : P625L8530S3O0.box = b := Option.some.inj (sourceP625L8530S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0055.rowP625L8530S3O0 p w inside
  · subst k
    have same : P625L8594S1O0.box = b := Option.some.inj (sourceP625L8594S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0055.rowP625L8594S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0055
