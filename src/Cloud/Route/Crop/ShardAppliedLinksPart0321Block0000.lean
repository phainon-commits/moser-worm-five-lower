import Cloud.Route.Crop.AppliedLinksPart0321Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0321Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((321,114,4,0),P321L114S4O0.box),((321,114,6,0),P321L114S6O0.box),((321,128,0,0),P321L128S0O0.box),((321,128,1,0),P321L128S1O0.box),((321,128,2,0),P321L128S2O0.box),((321,130,2,0),P321L130S2O0.box),((321,138,0,0),P321L138S0O0.box),((321,138,1,0),P321L138S1O0.box),((321,138,2,0),P321L138S2O0.box),((321,138,5,0),P321L138S5O0.box),((321,142,0,0),P321L142S0O0.box),((321,142,1,0),P321L142S1O0.box),((321,142,3,0),P321L142S3O0.box),((321,228,0,0),P321L228S0O0.box),((321,228,2,0),P321L228S2O0.box),((321,228,3,0),P321L228S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP321L114S4O0 : source (321,114,4,0) = some P321L114S4O0.box := by decide +kernel
theorem sourceP321L114S6O0 : source (321,114,6,0) = some P321L114S6O0.box := by decide +kernel
theorem sourceP321L128S0O0 : source (321,128,0,0) = some P321L128S0O0.box := by decide +kernel
theorem sourceP321L128S1O0 : source (321,128,1,0) = some P321L128S1O0.box := by decide +kernel
theorem sourceP321L128S2O0 : source (321,128,2,0) = some P321L128S2O0.box := by decide +kernel
theorem sourceP321L130S2O0 : source (321,130,2,0) = some P321L130S2O0.box := by decide +kernel
theorem sourceP321L138S0O0 : source (321,138,0,0) = some P321L138S0O0.box := by decide +kernel
theorem sourceP321L138S1O0 : source (321,138,1,0) = some P321L138S1O0.box := by decide +kernel
theorem sourceP321L138S2O0 : source (321,138,2,0) = some P321L138S2O0.box := by decide +kernel
theorem sourceP321L138S5O0 : source (321,138,5,0) = some P321L138S5O0.box := by decide +kernel
theorem sourceP321L142S0O0 : source (321,142,0,0) = some P321L142S0O0.box := by decide +kernel
theorem sourceP321L142S1O0 : source (321,142,1,0) = some P321L142S1O0.box := by decide +kernel
theorem sourceP321L142S3O0 : source (321,142,3,0) = some P321L142S3O0.box := by decide +kernel
theorem sourceP321L228S0O0 : source (321,228,0,0) = some P321L228S0O0.box := by decide +kernel
theorem sourceP321L228S2O0 : source (321,228,2,0) = some P321L228S2O0.box := by decide +kernel
theorem sourceP321L228S3O0 : source (321,228,3,0) = some P321L228S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (321,114,4,0) ∨ k = (321,114,6,0) ∨ k = (321,128,0,0) ∨ k = (321,128,1,0) ∨ k = (321,128,2,0) ∨ k = (321,130,2,0) ∨ k = (321,138,0,0) ∨ k = (321,138,1,0) ∨ k = (321,138,2,0) ∨ k = (321,138,5,0) ∨ k = (321,142,0,0) ∨ k = (321,142,1,0) ∨ k = (321,142,3,0) ∨ k = (321,228,0,0) ∨ k = (321,228,2,0) ∨ k = (321,228,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0321.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P321L114S4O0.box = b := Option.some.inj (sourceP321L114S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0000.rowP321L114S4O0 p w inside
  · subst k
    have same : P321L114S6O0.box = b := Option.some.inj (sourceP321L114S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0000.rowP321L114S6O0 p w inside
  · subst k
    have same : P321L128S0O0.box = b := Option.some.inj (sourceP321L128S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0000.rowP321L128S0O0 p w inside
  · subst k
    have same : P321L128S1O0.box = b := Option.some.inj (sourceP321L128S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0000.rowP321L128S1O0 p w inside
  · subst k
    have same : P321L128S2O0.box = b := Option.some.inj (sourceP321L128S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0000.rowP321L128S2O0 p w inside
  · subst k
    have same : P321L130S2O0.box = b := Option.some.inj (sourceP321L130S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0000.rowP321L130S2O0 p w inside
  · subst k
    have same : P321L138S0O0.box = b := Option.some.inj (sourceP321L138S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0000.rowP321L138S0O0 p w inside
  · subst k
    have same : P321L138S1O0.box = b := Option.some.inj (sourceP321L138S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0000.rowP321L138S1O0 p w inside
  · subst k
    have same : P321L138S2O0.box = b := Option.some.inj (sourceP321L138S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0000.rowP321L138S2O0 p w inside
  · subst k
    have same : P321L138S5O0.box = b := Option.some.inj (sourceP321L138S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0000.rowP321L138S5O0 p w inside
  · subst k
    have same : P321L142S0O0.box = b := Option.some.inj (sourceP321L142S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0000.rowP321L142S0O0 p w inside
  · subst k
    have same : P321L142S1O0.box = b := Option.some.inj (sourceP321L142S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0000.rowP321L142S1O0 p w inside
  · subst k
    have same : P321L142S3O0.box = b := Option.some.inj (sourceP321L142S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0000.rowP321L142S3O0 p w inside
  · subst k
    have same : P321L228S0O0.box = b := Option.some.inj (sourceP321L228S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0000.rowP321L228S0O0 p w inside
  · subst k
    have same : P321L228S2O0.box = b := Option.some.inj (sourceP321L228S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0000.rowP321L228S2O0 p w inside
  · subst k
    have same : P321L228S3O0.box = b := Option.some.inj (sourceP321L228S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0000.rowP321L228S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0321Block0000
