import Cloud.Route.Crop.AppliedLinksPart0783Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,98,0,0),P783L98S0O0.box),((783,98,1,0),P783L98S1O0.box),((783,191,0,0),P783L191S0O0.box),((783,191,2,0),P783L191S2O0.box),((783,191,3,0),P783L191S3O0.box),((783,217,0,0),P783L217S0O0.box),((783,217,1,0),P783L217S1O0.box),((783,217,2,0),P783L217S2O0.box),((783,217,3,0),P783L217S3O0.box),((783,217,4,0),P783L217S4O0.box),((783,217,5,0),P783L217S5O0.box),((783,217,6,0),P783L217S6O0.box),((783,217,7,0),P783L217S7O0.box),((783,217,8,0),P783L217S8O0.box),((783,219,0,0),P783L219S0O0.box),((783,219,1,0),P783L219S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L98S0O0 : source (783,98,0,0) = some P783L98S0O0.box := by decide +kernel
theorem sourceP783L98S1O0 : source (783,98,1,0) = some P783L98S1O0.box := by decide +kernel
theorem sourceP783L191S0O0 : source (783,191,0,0) = some P783L191S0O0.box := by decide +kernel
theorem sourceP783L191S2O0 : source (783,191,2,0) = some P783L191S2O0.box := by decide +kernel
theorem sourceP783L191S3O0 : source (783,191,3,0) = some P783L191S3O0.box := by decide +kernel
theorem sourceP783L217S0O0 : source (783,217,0,0) = some P783L217S0O0.box := by decide +kernel
theorem sourceP783L217S1O0 : source (783,217,1,0) = some P783L217S1O0.box := by decide +kernel
theorem sourceP783L217S2O0 : source (783,217,2,0) = some P783L217S2O0.box := by decide +kernel
theorem sourceP783L217S3O0 : source (783,217,3,0) = some P783L217S3O0.box := by decide +kernel
theorem sourceP783L217S4O0 : source (783,217,4,0) = some P783L217S4O0.box := by decide +kernel
theorem sourceP783L217S5O0 : source (783,217,5,0) = some P783L217S5O0.box := by decide +kernel
theorem sourceP783L217S6O0 : source (783,217,6,0) = some P783L217S6O0.box := by decide +kernel
theorem sourceP783L217S7O0 : source (783,217,7,0) = some P783L217S7O0.box := by decide +kernel
theorem sourceP783L217S8O0 : source (783,217,8,0) = some P783L217S8O0.box := by decide +kernel
theorem sourceP783L219S0O0 : source (783,219,0,0) = some P783L219S0O0.box := by decide +kernel
theorem sourceP783L219S1O0 : source (783,219,1,0) = some P783L219S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,98,0,0) ∨ k = (783,98,1,0) ∨ k = (783,191,0,0) ∨ k = (783,191,2,0) ∨ k = (783,191,3,0) ∨ k = (783,217,0,0) ∨ k = (783,217,1,0) ∨ k = (783,217,2,0) ∨ k = (783,217,3,0) ∨ k = (783,217,4,0) ∨ k = (783,217,5,0) ∨ k = (783,217,6,0) ∨ k = (783,217,7,0) ∨ k = (783,217,8,0) ∨ k = (783,219,0,0) ∨ k = (783,219,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L98S0O0.box = b := Option.some.inj (sourceP783L98S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0000.rowP783L98S0O0 p w inside
  · subst k
    have same : P783L98S1O0.box = b := Option.some.inj (sourceP783L98S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0000.rowP783L98S1O0 p w inside
  · subst k
    have same : P783L191S0O0.box = b := Option.some.inj (sourceP783L191S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0000.rowP783L191S0O0 p w inside
  · subst k
    have same : P783L191S2O0.box = b := Option.some.inj (sourceP783L191S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0000.rowP783L191S2O0 p w inside
  · subst k
    have same : P783L191S3O0.box = b := Option.some.inj (sourceP783L191S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0000.rowP783L191S3O0 p w inside
  · subst k
    have same : P783L217S0O0.box = b := Option.some.inj (sourceP783L217S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0000.rowP783L217S0O0 p w inside
  · subst k
    have same : P783L217S1O0.box = b := Option.some.inj (sourceP783L217S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0000.rowP783L217S1O0 p w inside
  · subst k
    have same : P783L217S2O0.box = b := Option.some.inj (sourceP783L217S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0000.rowP783L217S2O0 p w inside
  · subst k
    have same : P783L217S3O0.box = b := Option.some.inj (sourceP783L217S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0000.rowP783L217S3O0 p w inside
  · subst k
    have same : P783L217S4O0.box = b := Option.some.inj (sourceP783L217S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0000.rowP783L217S4O0 p w inside
  · subst k
    have same : P783L217S5O0.box = b := Option.some.inj (sourceP783L217S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0000.rowP783L217S5O0 p w inside
  · subst k
    have same : P783L217S6O0.box = b := Option.some.inj (sourceP783L217S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0000.rowP783L217S6O0 p w inside
  · subst k
    have same : P783L217S7O0.box = b := Option.some.inj (sourceP783L217S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0000.rowP783L217S7O0 p w inside
  · subst k
    have same : P783L217S8O0.box = b := Option.some.inj (sourceP783L217S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0000.rowP783L217S8O0 p w inside
  · subst k
    have same : P783L219S0O0.box = b := Option.some.inj (sourceP783L219S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0000.rowP783L219S0O0 p w inside
  · subst k
    have same : P783L219S1O0.box = b := Option.some.inj (sourceP783L219S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0000.rowP783L219S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0000
