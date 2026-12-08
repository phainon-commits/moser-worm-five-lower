import Cloud.Route.Crop.AppliedLinksPart0515Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((515,161,0,0),P515L161S0O0.box),((515,161,1,0),P515L161S1O0.box),((515,170,3,0),P515L170S3O0.box),((515,170,4,0),P515L170S4O0.box),((515,170,5,0),P515L170S5O0.box),((515,170,6,0),P515L170S6O0.box),((515,412,1,0),P515L412S1O0.box),((515,434,1,0),P515L434S1O0.box),((515,435,2,0),P515L435S2O0.box),((515,495,0,0),P515L495S0O0.box),((515,495,3,0),P515L495S3O0.box),((515,869,1,0),P515L869S1O0.box),((515,869,2,0),P515L869S2O0.box),((515,999,1,0),P515L999S1O0.box),((515,999,2,0),P515L999S2O0.box),((515,999,3,0),P515L999S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP515L161S0O0 : source (515,161,0,0) = some P515L161S0O0.box := by decide +kernel
theorem sourceP515L161S1O0 : source (515,161,1,0) = some P515L161S1O0.box := by decide +kernel
theorem sourceP515L170S3O0 : source (515,170,3,0) = some P515L170S3O0.box := by decide +kernel
theorem sourceP515L170S4O0 : source (515,170,4,0) = some P515L170S4O0.box := by decide +kernel
theorem sourceP515L170S5O0 : source (515,170,5,0) = some P515L170S5O0.box := by decide +kernel
theorem sourceP515L170S6O0 : source (515,170,6,0) = some P515L170S6O0.box := by decide +kernel
theorem sourceP515L412S1O0 : source (515,412,1,0) = some P515L412S1O0.box := by decide +kernel
theorem sourceP515L434S1O0 : source (515,434,1,0) = some P515L434S1O0.box := by decide +kernel
theorem sourceP515L435S2O0 : source (515,435,2,0) = some P515L435S2O0.box := by decide +kernel
theorem sourceP515L495S0O0 : source (515,495,0,0) = some P515L495S0O0.box := by decide +kernel
theorem sourceP515L495S3O0 : source (515,495,3,0) = some P515L495S3O0.box := by decide +kernel
theorem sourceP515L869S1O0 : source (515,869,1,0) = some P515L869S1O0.box := by decide +kernel
theorem sourceP515L869S2O0 : source (515,869,2,0) = some P515L869S2O0.box := by decide +kernel
theorem sourceP515L999S1O0 : source (515,999,1,0) = some P515L999S1O0.box := by decide +kernel
theorem sourceP515L999S2O0 : source (515,999,2,0) = some P515L999S2O0.box := by decide +kernel
theorem sourceP515L999S3O0 : source (515,999,3,0) = some P515L999S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (515,161,0,0) ∨ k = (515,161,1,0) ∨ k = (515,170,3,0) ∨ k = (515,170,4,0) ∨ k = (515,170,5,0) ∨ k = (515,170,6,0) ∨ k = (515,412,1,0) ∨ k = (515,434,1,0) ∨ k = (515,435,2,0) ∨ k = (515,495,0,0) ∨ k = (515,495,3,0) ∨ k = (515,869,1,0) ∨ k = (515,869,2,0) ∨ k = (515,999,1,0) ∨ k = (515,999,2,0) ∨ k = (515,999,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0515.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P515L161S0O0.box = b := Option.some.inj (sourceP515L161S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0000.rowP515L161S0O0 p w inside
  · subst k
    have same : P515L161S1O0.box = b := Option.some.inj (sourceP515L161S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0000.rowP515L161S1O0 p w inside
  · subst k
    have same : P515L170S3O0.box = b := Option.some.inj (sourceP515L170S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0000.rowP515L170S3O0 p w inside
  · subst k
    have same : P515L170S4O0.box = b := Option.some.inj (sourceP515L170S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0000.rowP515L170S4O0 p w inside
  · subst k
    have same : P515L170S5O0.box = b := Option.some.inj (sourceP515L170S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0000.rowP515L170S5O0 p w inside
  · subst k
    have same : P515L170S6O0.box = b := Option.some.inj (sourceP515L170S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0000.rowP515L170S6O0 p w inside
  · subst k
    have same : P515L412S1O0.box = b := Option.some.inj (sourceP515L412S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0000.rowP515L412S1O0 p w inside
  · subst k
    have same : P515L434S1O0.box = b := Option.some.inj (sourceP515L434S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0000.rowP515L434S1O0 p w inside
  · subst k
    have same : P515L435S2O0.box = b := Option.some.inj (sourceP515L435S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0000.rowP515L435S2O0 p w inside
  · subst k
    have same : P515L495S0O0.box = b := Option.some.inj (sourceP515L495S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0000.rowP515L495S0O0 p w inside
  · subst k
    have same : P515L495S3O0.box = b := Option.some.inj (sourceP515L495S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0000.rowP515L495S3O0 p w inside
  · subst k
    have same : P515L869S1O0.box = b := Option.some.inj (sourceP515L869S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0000.rowP515L869S1O0 p w inside
  · subst k
    have same : P515L869S2O0.box = b := Option.some.inj (sourceP515L869S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0000.rowP515L869S2O0 p w inside
  · subst k
    have same : P515L999S1O0.box = b := Option.some.inj (sourceP515L999S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0000.rowP515L999S1O0 p w inside
  · subst k
    have same : P515L999S2O0.box = b := Option.some.inj (sourceP515L999S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0000.rowP515L999S2O0 p w inside
  · subst k
    have same : P515L999S3O0.box = b := Option.some.inj (sourceP515L999S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0000.rowP515L999S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0000
