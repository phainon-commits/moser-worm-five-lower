import Cloud.Route.Crop.AppliedLinksPart0625Block0018
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0018
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,3128,2,0),P625L3128S2O0.box),((625,3323,2,0),P625L3323S2O0.box),((625,3387,0,0),P625L3387S0O0.box),((625,3430,1,0),P625L3430S1O0.box),((625,3430,3,0),P625L3430S3O0.box),((625,3462,0,0),P625L3462S0O0.box),((625,3527,0,0),P625L3527S0O0.box),((625,3527,1,0),P625L3527S1O0.box),((625,3527,2,0),P625L3527S2O0.box),((625,3527,3,0),P625L3527S3O0.box),((625,3527,4,0),P625L3527S4O0.box),((625,3675,18,0),P625L3675S18O0.box),((625,3678,11,0),P625L3678S11O0.box),((625,3708,0,0),P625L3708S0O0.box),((625,3754,4,0),P625L3754S4O0.box),((625,3754,8,0),P625L3754S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L3128S2O0 : source (625,3128,2,0) = some P625L3128S2O0.box := by decide +kernel
theorem sourceP625L3323S2O0 : source (625,3323,2,0) = some P625L3323S2O0.box := by decide +kernel
theorem sourceP625L3387S0O0 : source (625,3387,0,0) = some P625L3387S0O0.box := by decide +kernel
theorem sourceP625L3430S1O0 : source (625,3430,1,0) = some P625L3430S1O0.box := by decide +kernel
theorem sourceP625L3430S3O0 : source (625,3430,3,0) = some P625L3430S3O0.box := by decide +kernel
theorem sourceP625L3462S0O0 : source (625,3462,0,0) = some P625L3462S0O0.box := by decide +kernel
theorem sourceP625L3527S0O0 : source (625,3527,0,0) = some P625L3527S0O0.box := by decide +kernel
theorem sourceP625L3527S1O0 : source (625,3527,1,0) = some P625L3527S1O0.box := by decide +kernel
theorem sourceP625L3527S2O0 : source (625,3527,2,0) = some P625L3527S2O0.box := by decide +kernel
theorem sourceP625L3527S3O0 : source (625,3527,3,0) = some P625L3527S3O0.box := by decide +kernel
theorem sourceP625L3527S4O0 : source (625,3527,4,0) = some P625L3527S4O0.box := by decide +kernel
theorem sourceP625L3675S18O0 : source (625,3675,18,0) = some P625L3675S18O0.box := by decide +kernel
theorem sourceP625L3678S11O0 : source (625,3678,11,0) = some P625L3678S11O0.box := by decide +kernel
theorem sourceP625L3708S0O0 : source (625,3708,0,0) = some P625L3708S0O0.box := by decide +kernel
theorem sourceP625L3754S4O0 : source (625,3754,4,0) = some P625L3754S4O0.box := by decide +kernel
theorem sourceP625L3754S8O0 : source (625,3754,8,0) = some P625L3754S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,3128,2,0) ∨ k = (625,3323,2,0) ∨ k = (625,3387,0,0) ∨ k = (625,3430,1,0) ∨ k = (625,3430,3,0) ∨ k = (625,3462,0,0) ∨ k = (625,3527,0,0) ∨ k = (625,3527,1,0) ∨ k = (625,3527,2,0) ∨ k = (625,3527,3,0) ∨ k = (625,3527,4,0) ∨ k = (625,3675,18,0) ∨ k = (625,3678,11,0) ∨ k = (625,3708,0,0) ∨ k = (625,3754,4,0) ∨ k = (625,3754,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L3128S2O0.box = b := Option.some.inj (sourceP625L3128S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0018.rowP625L3128S2O0 p w inside
  · subst k
    have same : P625L3323S2O0.box = b := Option.some.inj (sourceP625L3323S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0018.rowP625L3323S2O0 p w inside
  · subst k
    have same : P625L3387S0O0.box = b := Option.some.inj (sourceP625L3387S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0018.rowP625L3387S0O0 p w inside
  · subst k
    have same : P625L3430S1O0.box = b := Option.some.inj (sourceP625L3430S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0018.rowP625L3430S1O0 p w inside
  · subst k
    have same : P625L3430S3O0.box = b := Option.some.inj (sourceP625L3430S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0018.rowP625L3430S3O0 p w inside
  · subst k
    have same : P625L3462S0O0.box = b := Option.some.inj (sourceP625L3462S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0018.rowP625L3462S0O0 p w inside
  · subst k
    have same : P625L3527S0O0.box = b := Option.some.inj (sourceP625L3527S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0018.rowP625L3527S0O0 p w inside
  · subst k
    have same : P625L3527S1O0.box = b := Option.some.inj (sourceP625L3527S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0018.rowP625L3527S1O0 p w inside
  · subst k
    have same : P625L3527S2O0.box = b := Option.some.inj (sourceP625L3527S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0018.rowP625L3527S2O0 p w inside
  · subst k
    have same : P625L3527S3O0.box = b := Option.some.inj (sourceP625L3527S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0018.rowP625L3527S3O0 p w inside
  · subst k
    have same : P625L3527S4O0.box = b := Option.some.inj (sourceP625L3527S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0018.rowP625L3527S4O0 p w inside
  · subst k
    have same : P625L3675S18O0.box = b := Option.some.inj (sourceP625L3675S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0018.rowP625L3675S18O0 p w inside
  · subst k
    have same : P625L3678S11O0.box = b := Option.some.inj (sourceP625L3678S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0018.rowP625L3678S11O0 p w inside
  · subst k
    have same : P625L3708S0O0.box = b := Option.some.inj (sourceP625L3708S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0018.rowP625L3708S0O0 p w inside
  · subst k
    have same : P625L3754S4O0.box = b := Option.some.inj (sourceP625L3754S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0018.rowP625L3754S4O0 p w inside
  · subst k
    have same : P625L3754S8O0.box = b := Option.some.inj (sourceP625L3754S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0018.rowP625L3754S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0018
