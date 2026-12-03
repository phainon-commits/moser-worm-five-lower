import Cloud.Route.Crop.AppliedLinksPart0513Block0038
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0038
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,8054,8,0),P513L8054S8O0.box),((513,8069,1,0),P513L8069S1O0.box),((513,8069,6,0),P513L8069S6O0.box),((513,8069,7,0),P513L8069S7O0.box),((513,8069,15,0),P513L8069S15O0.box),((513,8069,16,0),P513L8069S16O0.box),((513,8069,17,0),P513L8069S17O0.box),((513,8073,1,0),P513L8073S1O0.box),((513,8073,5,0),P513L8073S5O0.box),((513,8073,9,0),P513L8073S9O0.box),((513,8073,11,0),P513L8073S11O0.box),((513,8073,14,0),P513L8073S14O0.box),((513,8074,5,0),P513L8074S5O0.box),((513,8074,6,0),P513L8074S6O0.box),((513,8074,8,0),P513L8074S8O0.box),((513,8074,11,0),P513L8074S11O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L8054S8O0 : source (513,8054,8,0) = some P513L8054S8O0.box := by decide +kernel
theorem sourceP513L8069S1O0 : source (513,8069,1,0) = some P513L8069S1O0.box := by decide +kernel
theorem sourceP513L8069S6O0 : source (513,8069,6,0) = some P513L8069S6O0.box := by decide +kernel
theorem sourceP513L8069S7O0 : source (513,8069,7,0) = some P513L8069S7O0.box := by decide +kernel
theorem sourceP513L8069S15O0 : source (513,8069,15,0) = some P513L8069S15O0.box := by decide +kernel
theorem sourceP513L8069S16O0 : source (513,8069,16,0) = some P513L8069S16O0.box := by decide +kernel
theorem sourceP513L8069S17O0 : source (513,8069,17,0) = some P513L8069S17O0.box := by decide +kernel
theorem sourceP513L8073S1O0 : source (513,8073,1,0) = some P513L8073S1O0.box := by decide +kernel
theorem sourceP513L8073S5O0 : source (513,8073,5,0) = some P513L8073S5O0.box := by decide +kernel
theorem sourceP513L8073S9O0 : source (513,8073,9,0) = some P513L8073S9O0.box := by decide +kernel
theorem sourceP513L8073S11O0 : source (513,8073,11,0) = some P513L8073S11O0.box := by decide +kernel
theorem sourceP513L8073S14O0 : source (513,8073,14,0) = some P513L8073S14O0.box := by decide +kernel
theorem sourceP513L8074S5O0 : source (513,8074,5,0) = some P513L8074S5O0.box := by decide +kernel
theorem sourceP513L8074S6O0 : source (513,8074,6,0) = some P513L8074S6O0.box := by decide +kernel
theorem sourceP513L8074S8O0 : source (513,8074,8,0) = some P513L8074S8O0.box := by decide +kernel
theorem sourceP513L8074S11O0 : source (513,8074,11,0) = some P513L8074S11O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,8054,8,0) ∨ k = (513,8069,1,0) ∨ k = (513,8069,6,0) ∨ k = (513,8069,7,0) ∨ k = (513,8069,15,0) ∨ k = (513,8069,16,0) ∨ k = (513,8069,17,0) ∨ k = (513,8073,1,0) ∨ k = (513,8073,5,0) ∨ k = (513,8073,9,0) ∨ k = (513,8073,11,0) ∨ k = (513,8073,14,0) ∨ k = (513,8074,5,0) ∨ k = (513,8074,6,0) ∨ k = (513,8074,8,0) ∨ k = (513,8074,11,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L8054S8O0.box = b := Option.some.inj (sourceP513L8054S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0038.rowP513L8054S8O0 p w inside
  · subst k
    have same : P513L8069S1O0.box = b := Option.some.inj (sourceP513L8069S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0038.rowP513L8069S1O0 p w inside
  · subst k
    have same : P513L8069S6O0.box = b := Option.some.inj (sourceP513L8069S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0038.rowP513L8069S6O0 p w inside
  · subst k
    have same : P513L8069S7O0.box = b := Option.some.inj (sourceP513L8069S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0038.rowP513L8069S7O0 p w inside
  · subst k
    have same : P513L8069S15O0.box = b := Option.some.inj (sourceP513L8069S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0038.rowP513L8069S15O0 p w inside
  · subst k
    have same : P513L8069S16O0.box = b := Option.some.inj (sourceP513L8069S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0038.rowP513L8069S16O0 p w inside
  · subst k
    have same : P513L8069S17O0.box = b := Option.some.inj (sourceP513L8069S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0038.rowP513L8069S17O0 p w inside
  · subst k
    have same : P513L8073S1O0.box = b := Option.some.inj (sourceP513L8073S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0038.rowP513L8073S1O0 p w inside
  · subst k
    have same : P513L8073S5O0.box = b := Option.some.inj (sourceP513L8073S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0038.rowP513L8073S5O0 p w inside
  · subst k
    have same : P513L8073S9O0.box = b := Option.some.inj (sourceP513L8073S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0038.rowP513L8073S9O0 p w inside
  · subst k
    have same : P513L8073S11O0.box = b := Option.some.inj (sourceP513L8073S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0038.rowP513L8073S11O0 p w inside
  · subst k
    have same : P513L8073S14O0.box = b := Option.some.inj (sourceP513L8073S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0038.rowP513L8073S14O0 p w inside
  · subst k
    have same : P513L8074S5O0.box = b := Option.some.inj (sourceP513L8074S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0038.rowP513L8074S5O0 p w inside
  · subst k
    have same : P513L8074S6O0.box = b := Option.some.inj (sourceP513L8074S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0038.rowP513L8074S6O0 p w inside
  · subst k
    have same : P513L8074S8O0.box = b := Option.some.inj (sourceP513L8074S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0038.rowP513L8074S8O0 p w inside
  · subst k
    have same : P513L8074S11O0.box = b := Option.some.inj (sourceP513L8074S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0038.rowP513L8074S11O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0038
