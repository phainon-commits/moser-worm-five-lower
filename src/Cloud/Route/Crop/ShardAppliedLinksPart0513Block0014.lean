import Cloud.Route.Crop.AppliedLinksPart0513Block0014
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,4775,1,0),P513L4775S1O0.box),((513,4777,0,0),P513L4777S0O0.box),((513,4777,1,0),P513L4777S1O0.box),((513,4777,2,0),P513L4777S2O0.box),((513,4778,4,0),P513L4778S4O0.box),((513,4780,1,0),P513L4780S1O0.box),((513,4780,2,0),P513L4780S2O0.box),((513,4780,3,0),P513L4780S3O0.box),((513,4780,5,0),P513L4780S5O0.box),((513,4780,7,0),P513L4780S7O0.box),((513,4789,4,0),P513L4789S4O0.box),((513,4790,1,0),P513L4790S1O0.box),((513,4793,1,0),P513L4793S1O0.box),((513,4793,2,0),P513L4793S2O0.box),((513,4793,3,0),P513L4793S3O0.box),((513,4793,4,0),P513L4793S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L4775S1O0 : source (513,4775,1,0) = some P513L4775S1O0.box := by decide +kernel
theorem sourceP513L4777S0O0 : source (513,4777,0,0) = some P513L4777S0O0.box := by decide +kernel
theorem sourceP513L4777S1O0 : source (513,4777,1,0) = some P513L4777S1O0.box := by decide +kernel
theorem sourceP513L4777S2O0 : source (513,4777,2,0) = some P513L4777S2O0.box := by decide +kernel
theorem sourceP513L4778S4O0 : source (513,4778,4,0) = some P513L4778S4O0.box := by decide +kernel
theorem sourceP513L4780S1O0 : source (513,4780,1,0) = some P513L4780S1O0.box := by decide +kernel
theorem sourceP513L4780S2O0 : source (513,4780,2,0) = some P513L4780S2O0.box := by decide +kernel
theorem sourceP513L4780S3O0 : source (513,4780,3,0) = some P513L4780S3O0.box := by decide +kernel
theorem sourceP513L4780S5O0 : source (513,4780,5,0) = some P513L4780S5O0.box := by decide +kernel
theorem sourceP513L4780S7O0 : source (513,4780,7,0) = some P513L4780S7O0.box := by decide +kernel
theorem sourceP513L4789S4O0 : source (513,4789,4,0) = some P513L4789S4O0.box := by decide +kernel
theorem sourceP513L4790S1O0 : source (513,4790,1,0) = some P513L4790S1O0.box := by decide +kernel
theorem sourceP513L4793S1O0 : source (513,4793,1,0) = some P513L4793S1O0.box := by decide +kernel
theorem sourceP513L4793S2O0 : source (513,4793,2,0) = some P513L4793S2O0.box := by decide +kernel
theorem sourceP513L4793S3O0 : source (513,4793,3,0) = some P513L4793S3O0.box := by decide +kernel
theorem sourceP513L4793S4O0 : source (513,4793,4,0) = some P513L4793S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,4775,1,0) ∨ k = (513,4777,0,0) ∨ k = (513,4777,1,0) ∨ k = (513,4777,2,0) ∨ k = (513,4778,4,0) ∨ k = (513,4780,1,0) ∨ k = (513,4780,2,0) ∨ k = (513,4780,3,0) ∨ k = (513,4780,5,0) ∨ k = (513,4780,7,0) ∨ k = (513,4789,4,0) ∨ k = (513,4790,1,0) ∨ k = (513,4793,1,0) ∨ k = (513,4793,2,0) ∨ k = (513,4793,3,0) ∨ k = (513,4793,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L4775S1O0.box = b := Option.some.inj (sourceP513L4775S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0014.rowP513L4775S1O0 p w inside
  · subst k
    have same : P513L4777S0O0.box = b := Option.some.inj (sourceP513L4777S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0014.rowP513L4777S0O0 p w inside
  · subst k
    have same : P513L4777S1O0.box = b := Option.some.inj (sourceP513L4777S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0014.rowP513L4777S1O0 p w inside
  · subst k
    have same : P513L4777S2O0.box = b := Option.some.inj (sourceP513L4777S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0014.rowP513L4777S2O0 p w inside
  · subst k
    have same : P513L4778S4O0.box = b := Option.some.inj (sourceP513L4778S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0014.rowP513L4778S4O0 p w inside
  · subst k
    have same : P513L4780S1O0.box = b := Option.some.inj (sourceP513L4780S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0014.rowP513L4780S1O0 p w inside
  · subst k
    have same : P513L4780S2O0.box = b := Option.some.inj (sourceP513L4780S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0014.rowP513L4780S2O0 p w inside
  · subst k
    have same : P513L4780S3O0.box = b := Option.some.inj (sourceP513L4780S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0014.rowP513L4780S3O0 p w inside
  · subst k
    have same : P513L4780S5O0.box = b := Option.some.inj (sourceP513L4780S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0014.rowP513L4780S5O0 p w inside
  · subst k
    have same : P513L4780S7O0.box = b := Option.some.inj (sourceP513L4780S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0014.rowP513L4780S7O0 p w inside
  · subst k
    have same : P513L4789S4O0.box = b := Option.some.inj (sourceP513L4789S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0014.rowP513L4789S4O0 p w inside
  · subst k
    have same : P513L4790S1O0.box = b := Option.some.inj (sourceP513L4790S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0014.rowP513L4790S1O0 p w inside
  · subst k
    have same : P513L4793S1O0.box = b := Option.some.inj (sourceP513L4793S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0014.rowP513L4793S1O0 p w inside
  · subst k
    have same : P513L4793S2O0.box = b := Option.some.inj (sourceP513L4793S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0014.rowP513L4793S2O0 p w inside
  · subst k
    have same : P513L4793S3O0.box = b := Option.some.inj (sourceP513L4793S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0014.rowP513L4793S3O0 p w inside
  · subst k
    have same : P513L4793S4O0.box = b := Option.some.inj (sourceP513L4793S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0014.rowP513L4793S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0014
