import Cloud.Route.Crop.AppliedLinksPart0513Block0024
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0024
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,6859,1,0),P513L6859S1O0.box),((513,6860,0,0),P513L6860S0O0.box),((513,6862,0,0),P513L6862S0O0.box),((513,6865,1,0),P513L6865S1O0.box),((513,6870,0,0),P513L6870S0O0.box),((513,6870,1,0),P513L6870S1O0.box),((513,6870,2,0),P513L6870S2O0.box),((513,6878,0,0),P513L6878S0O0.box),((513,6879,2,0),P513L6879S2O0.box),((513,6880,1,0),P513L6880S1O0.box),((513,6882,0,0),P513L6882S0O0.box),((513,6882,1,0),P513L6882S1O0.box),((513,6882,2,0),P513L6882S2O0.box),((513,6882,3,0),P513L6882S3O0.box),((513,6882,5,0),P513L6882S5O0.box),((513,6884,0,0),P513L6884S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L6859S1O0 : source (513,6859,1,0) = some P513L6859S1O0.box := by decide +kernel
theorem sourceP513L6860S0O0 : source (513,6860,0,0) = some P513L6860S0O0.box := by decide +kernel
theorem sourceP513L6862S0O0 : source (513,6862,0,0) = some P513L6862S0O0.box := by decide +kernel
theorem sourceP513L6865S1O0 : source (513,6865,1,0) = some P513L6865S1O0.box := by decide +kernel
theorem sourceP513L6870S0O0 : source (513,6870,0,0) = some P513L6870S0O0.box := by decide +kernel
theorem sourceP513L6870S1O0 : source (513,6870,1,0) = some P513L6870S1O0.box := by decide +kernel
theorem sourceP513L6870S2O0 : source (513,6870,2,0) = some P513L6870S2O0.box := by decide +kernel
theorem sourceP513L6878S0O0 : source (513,6878,0,0) = some P513L6878S0O0.box := by decide +kernel
theorem sourceP513L6879S2O0 : source (513,6879,2,0) = some P513L6879S2O0.box := by decide +kernel
theorem sourceP513L6880S1O0 : source (513,6880,1,0) = some P513L6880S1O0.box := by decide +kernel
theorem sourceP513L6882S0O0 : source (513,6882,0,0) = some P513L6882S0O0.box := by decide +kernel
theorem sourceP513L6882S1O0 : source (513,6882,1,0) = some P513L6882S1O0.box := by decide +kernel
theorem sourceP513L6882S2O0 : source (513,6882,2,0) = some P513L6882S2O0.box := by decide +kernel
theorem sourceP513L6882S3O0 : source (513,6882,3,0) = some P513L6882S3O0.box := by decide +kernel
theorem sourceP513L6882S5O0 : source (513,6882,5,0) = some P513L6882S5O0.box := by decide +kernel
theorem sourceP513L6884S0O0 : source (513,6884,0,0) = some P513L6884S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,6859,1,0) ∨ k = (513,6860,0,0) ∨ k = (513,6862,0,0) ∨ k = (513,6865,1,0) ∨ k = (513,6870,0,0) ∨ k = (513,6870,1,0) ∨ k = (513,6870,2,0) ∨ k = (513,6878,0,0) ∨ k = (513,6879,2,0) ∨ k = (513,6880,1,0) ∨ k = (513,6882,0,0) ∨ k = (513,6882,1,0) ∨ k = (513,6882,2,0) ∨ k = (513,6882,3,0) ∨ k = (513,6882,5,0) ∨ k = (513,6884,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L6859S1O0.box = b := Option.some.inj (sourceP513L6859S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0024.rowP513L6859S1O0 p w inside
  · subst k
    have same : P513L6860S0O0.box = b := Option.some.inj (sourceP513L6860S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0024.rowP513L6860S0O0 p w inside
  · subst k
    have same : P513L6862S0O0.box = b := Option.some.inj (sourceP513L6862S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0024.rowP513L6862S0O0 p w inside
  · subst k
    have same : P513L6865S1O0.box = b := Option.some.inj (sourceP513L6865S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0024.rowP513L6865S1O0 p w inside
  · subst k
    have same : P513L6870S0O0.box = b := Option.some.inj (sourceP513L6870S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0024.rowP513L6870S0O0 p w inside
  · subst k
    have same : P513L6870S1O0.box = b := Option.some.inj (sourceP513L6870S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0024.rowP513L6870S1O0 p w inside
  · subst k
    have same : P513L6870S2O0.box = b := Option.some.inj (sourceP513L6870S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0024.rowP513L6870S2O0 p w inside
  · subst k
    have same : P513L6878S0O0.box = b := Option.some.inj (sourceP513L6878S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0024.rowP513L6878S0O0 p w inside
  · subst k
    have same : P513L6879S2O0.box = b := Option.some.inj (sourceP513L6879S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0024.rowP513L6879S2O0 p w inside
  · subst k
    have same : P513L6880S1O0.box = b := Option.some.inj (sourceP513L6880S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0024.rowP513L6880S1O0 p w inside
  · subst k
    have same : P513L6882S0O0.box = b := Option.some.inj (sourceP513L6882S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0024.rowP513L6882S0O0 p w inside
  · subst k
    have same : P513L6882S1O0.box = b := Option.some.inj (sourceP513L6882S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0024.rowP513L6882S1O0 p w inside
  · subst k
    have same : P513L6882S2O0.box = b := Option.some.inj (sourceP513L6882S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0024.rowP513L6882S2O0 p w inside
  · subst k
    have same : P513L6882S3O0.box = b := Option.some.inj (sourceP513L6882S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0024.rowP513L6882S3O0 p w inside
  · subst k
    have same : P513L6882S5O0.box = b := Option.some.inj (sourceP513L6882S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0024.rowP513L6882S5O0 p w inside
  · subst k
    have same : P513L6884S0O0.box = b := Option.some.inj (sourceP513L6884S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0024.rowP513L6884S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0024
