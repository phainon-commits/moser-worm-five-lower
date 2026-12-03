import Cloud.Route.Crop.AppliedLinksPart0414Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0414Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((414,963,1,0),P414L963S1O0.box),((414,963,2,0),P414L963S2O0.box),((414,963,3,0),P414L963S3O0.box),((414,967,0,0),P414L967S0O0.box),((414,967,1,0),P414L967S1O0.box),((414,967,2,0),P414L967S2O0.box),((414,1150,1,0),P414L1150S1O0.box),((414,1600,0,0),P414L1600S0O0.box),((414,1600,3,0),P414L1600S3O0.box),((414,1600,4,0),P414L1600S4O0.box),((414,1600,5,0),P414L1600S5O0.box),((414,1664,0,0),P414L1664S0O0.box),((414,1676,2,0),P414L1676S2O0.box),((414,1676,3,0),P414L1676S3O0.box),((414,1676,4,0),P414L1676S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP414L963S1O0 : source (414,963,1,0) = some P414L963S1O0.box := by decide +kernel
theorem sourceP414L963S2O0 : source (414,963,2,0) = some P414L963S2O0.box := by decide +kernel
theorem sourceP414L963S3O0 : source (414,963,3,0) = some P414L963S3O0.box := by decide +kernel
theorem sourceP414L967S0O0 : source (414,967,0,0) = some P414L967S0O0.box := by decide +kernel
theorem sourceP414L967S1O0 : source (414,967,1,0) = some P414L967S1O0.box := by decide +kernel
theorem sourceP414L967S2O0 : source (414,967,2,0) = some P414L967S2O0.box := by decide +kernel
theorem sourceP414L1150S1O0 : source (414,1150,1,0) = some P414L1150S1O0.box := by decide +kernel
theorem sourceP414L1600S0O0 : source (414,1600,0,0) = some P414L1600S0O0.box := by decide +kernel
theorem sourceP414L1600S3O0 : source (414,1600,3,0) = some P414L1600S3O0.box := by decide +kernel
theorem sourceP414L1600S4O0 : source (414,1600,4,0) = some P414L1600S4O0.box := by decide +kernel
theorem sourceP414L1600S5O0 : source (414,1600,5,0) = some P414L1600S5O0.box := by decide +kernel
theorem sourceP414L1664S0O0 : source (414,1664,0,0) = some P414L1664S0O0.box := by decide +kernel
theorem sourceP414L1676S2O0 : source (414,1676,2,0) = some P414L1676S2O0.box := by decide +kernel
theorem sourceP414L1676S3O0 : source (414,1676,3,0) = some P414L1676S3O0.box := by decide +kernel
theorem sourceP414L1676S4O0 : source (414,1676,4,0) = some P414L1676S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (414,963,1,0) ∨ k = (414,963,2,0) ∨ k = (414,963,3,0) ∨ k = (414,967,0,0) ∨ k = (414,967,1,0) ∨ k = (414,967,2,0) ∨ k = (414,1150,1,0) ∨ k = (414,1600,0,0) ∨ k = (414,1600,3,0) ∨ k = (414,1600,4,0) ∨ k = (414,1600,5,0) ∨ k = (414,1664,0,0) ∨ k = (414,1676,2,0) ∨ k = (414,1676,3,0) ∨ k = (414,1676,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0414.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14
  · subst k
    have same : P414L963S1O0.box = b := Option.some.inj (sourceP414L963S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0001.rowP414L963S1O0 p w inside
  · subst k
    have same : P414L963S2O0.box = b := Option.some.inj (sourceP414L963S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0001.rowP414L963S2O0 p w inside
  · subst k
    have same : P414L963S3O0.box = b := Option.some.inj (sourceP414L963S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0001.rowP414L963S3O0 p w inside
  · subst k
    have same : P414L967S0O0.box = b := Option.some.inj (sourceP414L967S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0001.rowP414L967S0O0 p w inside
  · subst k
    have same : P414L967S1O0.box = b := Option.some.inj (sourceP414L967S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0001.rowP414L967S1O0 p w inside
  · subst k
    have same : P414L967S2O0.box = b := Option.some.inj (sourceP414L967S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0001.rowP414L967S2O0 p w inside
  · subst k
    have same : P414L1150S1O0.box = b := Option.some.inj (sourceP414L1150S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0001.rowP414L1150S1O0 p w inside
  · subst k
    have same : P414L1600S0O0.box = b := Option.some.inj (sourceP414L1600S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0001.rowP414L1600S0O0 p w inside
  · subst k
    have same : P414L1600S3O0.box = b := Option.some.inj (sourceP414L1600S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0001.rowP414L1600S3O0 p w inside
  · subst k
    have same : P414L1600S4O0.box = b := Option.some.inj (sourceP414L1600S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0001.rowP414L1600S4O0 p w inside
  · subst k
    have same : P414L1600S5O0.box = b := Option.some.inj (sourceP414L1600S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0001.rowP414L1600S5O0 p w inside
  · subst k
    have same : P414L1664S0O0.box = b := Option.some.inj (sourceP414L1664S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0001.rowP414L1664S0O0 p w inside
  · subst k
    have same : P414L1676S2O0.box = b := Option.some.inj (sourceP414L1676S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0001.rowP414L1676S2O0 p w inside
  · subst k
    have same : P414L1676S3O0.box = b := Option.some.inj (sourceP414L1676S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0001.rowP414L1676S3O0 p w inside
  · subst k
    have same : P414L1676S4O0.box = b := Option.some.inj (sourceP414L1676S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0414Block0001.rowP414L1676S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0414Block0001
