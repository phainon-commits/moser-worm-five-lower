import Cloud.Route.Crop.AppliedLinksPart0625Block0054
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0054
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,8443,5,0),P625L8443S5O0.box),((625,8446,0,0),P625L8446S0O0.box),((625,8446,1,0),P625L8446S1O0.box),((625,8446,2,0),P625L8446S2O0.box),((625,8446,3,0),P625L8446S3O0.box),((625,8448,0,0),P625L8448S0O0.box),((625,8448,1,0),P625L8448S1O0.box),((625,8448,2,0),P625L8448S2O0.box),((625,8448,7,0),P625L8448S7O0.box),((625,8449,3,0),P625L8449S3O0.box),((625,8449,5,0),P625L8449S5O0.box),((625,8461,0,0),P625L8461S0O0.box),((625,8461,1,0),P625L8461S1O0.box),((625,8488,0,0),P625L8488S0O0.box),((625,8516,0,0),P625L8516S0O0.box),((625,8516,3,0),P625L8516S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L8443S5O0 : source (625,8443,5,0) = some P625L8443S5O0.box := by decide +kernel
theorem sourceP625L8446S0O0 : source (625,8446,0,0) = some P625L8446S0O0.box := by decide +kernel
theorem sourceP625L8446S1O0 : source (625,8446,1,0) = some P625L8446S1O0.box := by decide +kernel
theorem sourceP625L8446S2O0 : source (625,8446,2,0) = some P625L8446S2O0.box := by decide +kernel
theorem sourceP625L8446S3O0 : source (625,8446,3,0) = some P625L8446S3O0.box := by decide +kernel
theorem sourceP625L8448S0O0 : source (625,8448,0,0) = some P625L8448S0O0.box := by decide +kernel
theorem sourceP625L8448S1O0 : source (625,8448,1,0) = some P625L8448S1O0.box := by decide +kernel
theorem sourceP625L8448S2O0 : source (625,8448,2,0) = some P625L8448S2O0.box := by decide +kernel
theorem sourceP625L8448S7O0 : source (625,8448,7,0) = some P625L8448S7O0.box := by decide +kernel
theorem sourceP625L8449S3O0 : source (625,8449,3,0) = some P625L8449S3O0.box := by decide +kernel
theorem sourceP625L8449S5O0 : source (625,8449,5,0) = some P625L8449S5O0.box := by decide +kernel
theorem sourceP625L8461S0O0 : source (625,8461,0,0) = some P625L8461S0O0.box := by decide +kernel
theorem sourceP625L8461S1O0 : source (625,8461,1,0) = some P625L8461S1O0.box := by decide +kernel
theorem sourceP625L8488S0O0 : source (625,8488,0,0) = some P625L8488S0O0.box := by decide +kernel
theorem sourceP625L8516S0O0 : source (625,8516,0,0) = some P625L8516S0O0.box := by decide +kernel
theorem sourceP625L8516S3O0 : source (625,8516,3,0) = some P625L8516S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,8443,5,0) ∨ k = (625,8446,0,0) ∨ k = (625,8446,1,0) ∨ k = (625,8446,2,0) ∨ k = (625,8446,3,0) ∨ k = (625,8448,0,0) ∨ k = (625,8448,1,0) ∨ k = (625,8448,2,0) ∨ k = (625,8448,7,0) ∨ k = (625,8449,3,0) ∨ k = (625,8449,5,0) ∨ k = (625,8461,0,0) ∨ k = (625,8461,1,0) ∨ k = (625,8488,0,0) ∨ k = (625,8516,0,0) ∨ k = (625,8516,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L8443S5O0.box = b := Option.some.inj (sourceP625L8443S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0054.rowP625L8443S5O0 p w inside
  · subst k
    have same : P625L8446S0O0.box = b := Option.some.inj (sourceP625L8446S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0054.rowP625L8446S0O0 p w inside
  · subst k
    have same : P625L8446S1O0.box = b := Option.some.inj (sourceP625L8446S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0054.rowP625L8446S1O0 p w inside
  · subst k
    have same : P625L8446S2O0.box = b := Option.some.inj (sourceP625L8446S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0054.rowP625L8446S2O0 p w inside
  · subst k
    have same : P625L8446S3O0.box = b := Option.some.inj (sourceP625L8446S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0054.rowP625L8446S3O0 p w inside
  · subst k
    have same : P625L8448S0O0.box = b := Option.some.inj (sourceP625L8448S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0054.rowP625L8448S0O0 p w inside
  · subst k
    have same : P625L8448S1O0.box = b := Option.some.inj (sourceP625L8448S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0054.rowP625L8448S1O0 p w inside
  · subst k
    have same : P625L8448S2O0.box = b := Option.some.inj (sourceP625L8448S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0054.rowP625L8448S2O0 p w inside
  · subst k
    have same : P625L8448S7O0.box = b := Option.some.inj (sourceP625L8448S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0054.rowP625L8448S7O0 p w inside
  · subst k
    have same : P625L8449S3O0.box = b := Option.some.inj (sourceP625L8449S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0054.rowP625L8449S3O0 p w inside
  · subst k
    have same : P625L8449S5O0.box = b := Option.some.inj (sourceP625L8449S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0054.rowP625L8449S5O0 p w inside
  · subst k
    have same : P625L8461S0O0.box = b := Option.some.inj (sourceP625L8461S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0054.rowP625L8461S0O0 p w inside
  · subst k
    have same : P625L8461S1O0.box = b := Option.some.inj (sourceP625L8461S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0054.rowP625L8461S1O0 p w inside
  · subst k
    have same : P625L8488S0O0.box = b := Option.some.inj (sourceP625L8488S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0054.rowP625L8488S0O0 p w inside
  · subst k
    have same : P625L8516S0O0.box = b := Option.some.inj (sourceP625L8516S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0054.rowP625L8516S0O0 p w inside
  · subst k
    have same : P625L8516S3O0.box = b := Option.some.inj (sourceP625L8516S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0054.rowP625L8516S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0054
