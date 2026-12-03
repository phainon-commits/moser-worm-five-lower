import Cloud.Route.Crop.AppliedLinksPart0625Block0024
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0024
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,4418,0,0),P625L4418S0O0.box),((625,4418,1,0),P625L4418S1O0.box),((625,4442,0,0),P625L4442S0O0.box),((625,4519,2,0),P625L4519S2O0.box),((625,4543,0,0),P625L4543S0O0.box),((625,4618,0,0),P625L4618S0O0.box),((625,4618,5,0),P625L4618S5O0.box),((625,4619,0,0),P625L4619S0O0.box),((625,4620,2,0),P625L4620S2O0.box),((625,4627,0,0),P625L4627S0O0.box),((625,4627,1,0),P625L4627S1O0.box),((625,4627,3,0),P625L4627S3O0.box),((625,4637,0,0),P625L4637S0O0.box),((625,4673,2,0),P625L4673S2O0.box),((625,4674,0,0),P625L4674S0O0.box),((625,4674,1,0),P625L4674S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L4418S0O0 : source (625,4418,0,0) = some P625L4418S0O0.box := by decide +kernel
theorem sourceP625L4418S1O0 : source (625,4418,1,0) = some P625L4418S1O0.box := by decide +kernel
theorem sourceP625L4442S0O0 : source (625,4442,0,0) = some P625L4442S0O0.box := by decide +kernel
theorem sourceP625L4519S2O0 : source (625,4519,2,0) = some P625L4519S2O0.box := by decide +kernel
theorem sourceP625L4543S0O0 : source (625,4543,0,0) = some P625L4543S0O0.box := by decide +kernel
theorem sourceP625L4618S0O0 : source (625,4618,0,0) = some P625L4618S0O0.box := by decide +kernel
theorem sourceP625L4618S5O0 : source (625,4618,5,0) = some P625L4618S5O0.box := by decide +kernel
theorem sourceP625L4619S0O0 : source (625,4619,0,0) = some P625L4619S0O0.box := by decide +kernel
theorem sourceP625L4620S2O0 : source (625,4620,2,0) = some P625L4620S2O0.box := by decide +kernel
theorem sourceP625L4627S0O0 : source (625,4627,0,0) = some P625L4627S0O0.box := by decide +kernel
theorem sourceP625L4627S1O0 : source (625,4627,1,0) = some P625L4627S1O0.box := by decide +kernel
theorem sourceP625L4627S3O0 : source (625,4627,3,0) = some P625L4627S3O0.box := by decide +kernel
theorem sourceP625L4637S0O0 : source (625,4637,0,0) = some P625L4637S0O0.box := by decide +kernel
theorem sourceP625L4673S2O0 : source (625,4673,2,0) = some P625L4673S2O0.box := by decide +kernel
theorem sourceP625L4674S0O0 : source (625,4674,0,0) = some P625L4674S0O0.box := by decide +kernel
theorem sourceP625L4674S1O0 : source (625,4674,1,0) = some P625L4674S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,4418,0,0) ∨ k = (625,4418,1,0) ∨ k = (625,4442,0,0) ∨ k = (625,4519,2,0) ∨ k = (625,4543,0,0) ∨ k = (625,4618,0,0) ∨ k = (625,4618,5,0) ∨ k = (625,4619,0,0) ∨ k = (625,4620,2,0) ∨ k = (625,4627,0,0) ∨ k = (625,4627,1,0) ∨ k = (625,4627,3,0) ∨ k = (625,4637,0,0) ∨ k = (625,4673,2,0) ∨ k = (625,4674,0,0) ∨ k = (625,4674,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L4418S0O0.box = b := Option.some.inj (sourceP625L4418S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0024.rowP625L4418S0O0 p w inside
  · subst k
    have same : P625L4418S1O0.box = b := Option.some.inj (sourceP625L4418S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0024.rowP625L4418S1O0 p w inside
  · subst k
    have same : P625L4442S0O0.box = b := Option.some.inj (sourceP625L4442S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0024.rowP625L4442S0O0 p w inside
  · subst k
    have same : P625L4519S2O0.box = b := Option.some.inj (sourceP625L4519S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0024.rowP625L4519S2O0 p w inside
  · subst k
    have same : P625L4543S0O0.box = b := Option.some.inj (sourceP625L4543S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0024.rowP625L4543S0O0 p w inside
  · subst k
    have same : P625L4618S0O0.box = b := Option.some.inj (sourceP625L4618S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0024.rowP625L4618S0O0 p w inside
  · subst k
    have same : P625L4618S5O0.box = b := Option.some.inj (sourceP625L4618S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0024.rowP625L4618S5O0 p w inside
  · subst k
    have same : P625L4619S0O0.box = b := Option.some.inj (sourceP625L4619S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0024.rowP625L4619S0O0 p w inside
  · subst k
    have same : P625L4620S2O0.box = b := Option.some.inj (sourceP625L4620S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0024.rowP625L4620S2O0 p w inside
  · subst k
    have same : P625L4627S0O0.box = b := Option.some.inj (sourceP625L4627S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0024.rowP625L4627S0O0 p w inside
  · subst k
    have same : P625L4627S1O0.box = b := Option.some.inj (sourceP625L4627S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0024.rowP625L4627S1O0 p w inside
  · subst k
    have same : P625L4627S3O0.box = b := Option.some.inj (sourceP625L4627S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0024.rowP625L4627S3O0 p w inside
  · subst k
    have same : P625L4637S0O0.box = b := Option.some.inj (sourceP625L4637S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0024.rowP625L4637S0O0 p w inside
  · subst k
    have same : P625L4673S2O0.box = b := Option.some.inj (sourceP625L4673S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0024.rowP625L4673S2O0 p w inside
  · subst k
    have same : P625L4674S0O0.box = b := Option.some.inj (sourceP625L4674S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0024.rowP625L4674S0O0 p w inside
  · subst k
    have same : P625L4674S1O0.box = b := Option.some.inj (sourceP625L4674S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0024.rowP625L4674S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0024
