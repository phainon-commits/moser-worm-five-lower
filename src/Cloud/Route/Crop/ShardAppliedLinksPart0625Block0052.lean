import Cloud.Route.Crop.AppliedLinksPart0625Block0052
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0052
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,8327,4,0),P625L8327S4O0.box),((625,8360,2,0),P625L8360S2O0.box),((625,8367,1,0),P625L8367S1O0.box),((625,8367,4,0),P625L8367S4O0.box),((625,8367,5,0),P625L8367S5O0.box),((625,8374,0,0),P625L8374S0O0.box),((625,8374,1,0),P625L8374S1O0.box),((625,8374,3,0),P625L8374S3O0.box),((625,8387,0,0),P625L8387S0O0.box),((625,8387,1,0),P625L8387S1O0.box),((625,8399,1,0),P625L8399S1O0.box),((625,8399,2,0),P625L8399S2O0.box),((625,8399,3,0),P625L8399S3O0.box),((625,8399,4,0),P625L8399S4O0.box),((625,8399,5,0),P625L8399S5O0.box),((625,8401,0,0),P625L8401S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L8327S4O0 : source (625,8327,4,0) = some P625L8327S4O0.box := by decide +kernel
theorem sourceP625L8360S2O0 : source (625,8360,2,0) = some P625L8360S2O0.box := by decide +kernel
theorem sourceP625L8367S1O0 : source (625,8367,1,0) = some P625L8367S1O0.box := by decide +kernel
theorem sourceP625L8367S4O0 : source (625,8367,4,0) = some P625L8367S4O0.box := by decide +kernel
theorem sourceP625L8367S5O0 : source (625,8367,5,0) = some P625L8367S5O0.box := by decide +kernel
theorem sourceP625L8374S0O0 : source (625,8374,0,0) = some P625L8374S0O0.box := by decide +kernel
theorem sourceP625L8374S1O0 : source (625,8374,1,0) = some P625L8374S1O0.box := by decide +kernel
theorem sourceP625L8374S3O0 : source (625,8374,3,0) = some P625L8374S3O0.box := by decide +kernel
theorem sourceP625L8387S0O0 : source (625,8387,0,0) = some P625L8387S0O0.box := by decide +kernel
theorem sourceP625L8387S1O0 : source (625,8387,1,0) = some P625L8387S1O0.box := by decide +kernel
theorem sourceP625L8399S1O0 : source (625,8399,1,0) = some P625L8399S1O0.box := by decide +kernel
theorem sourceP625L8399S2O0 : source (625,8399,2,0) = some P625L8399S2O0.box := by decide +kernel
theorem sourceP625L8399S3O0 : source (625,8399,3,0) = some P625L8399S3O0.box := by decide +kernel
theorem sourceP625L8399S4O0 : source (625,8399,4,0) = some P625L8399S4O0.box := by decide +kernel
theorem sourceP625L8399S5O0 : source (625,8399,5,0) = some P625L8399S5O0.box := by decide +kernel
theorem sourceP625L8401S0O0 : source (625,8401,0,0) = some P625L8401S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,8327,4,0) ∨ k = (625,8360,2,0) ∨ k = (625,8367,1,0) ∨ k = (625,8367,4,0) ∨ k = (625,8367,5,0) ∨ k = (625,8374,0,0) ∨ k = (625,8374,1,0) ∨ k = (625,8374,3,0) ∨ k = (625,8387,0,0) ∨ k = (625,8387,1,0) ∨ k = (625,8399,1,0) ∨ k = (625,8399,2,0) ∨ k = (625,8399,3,0) ∨ k = (625,8399,4,0) ∨ k = (625,8399,5,0) ∨ k = (625,8401,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L8327S4O0.box = b := Option.some.inj (sourceP625L8327S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0052.rowP625L8327S4O0 p w inside
  · subst k
    have same : P625L8360S2O0.box = b := Option.some.inj (sourceP625L8360S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0052.rowP625L8360S2O0 p w inside
  · subst k
    have same : P625L8367S1O0.box = b := Option.some.inj (sourceP625L8367S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0052.rowP625L8367S1O0 p w inside
  · subst k
    have same : P625L8367S4O0.box = b := Option.some.inj (sourceP625L8367S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0052.rowP625L8367S4O0 p w inside
  · subst k
    have same : P625L8367S5O0.box = b := Option.some.inj (sourceP625L8367S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0052.rowP625L8367S5O0 p w inside
  · subst k
    have same : P625L8374S0O0.box = b := Option.some.inj (sourceP625L8374S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0052.rowP625L8374S0O0 p w inside
  · subst k
    have same : P625L8374S1O0.box = b := Option.some.inj (sourceP625L8374S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0052.rowP625L8374S1O0 p w inside
  · subst k
    have same : P625L8374S3O0.box = b := Option.some.inj (sourceP625L8374S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0052.rowP625L8374S3O0 p w inside
  · subst k
    have same : P625L8387S0O0.box = b := Option.some.inj (sourceP625L8387S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0052.rowP625L8387S0O0 p w inside
  · subst k
    have same : P625L8387S1O0.box = b := Option.some.inj (sourceP625L8387S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0052.rowP625L8387S1O0 p w inside
  · subst k
    have same : P625L8399S1O0.box = b := Option.some.inj (sourceP625L8399S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0052.rowP625L8399S1O0 p w inside
  · subst k
    have same : P625L8399S2O0.box = b := Option.some.inj (sourceP625L8399S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0052.rowP625L8399S2O0 p w inside
  · subst k
    have same : P625L8399S3O0.box = b := Option.some.inj (sourceP625L8399S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0052.rowP625L8399S3O0 p w inside
  · subst k
    have same : P625L8399S4O0.box = b := Option.some.inj (sourceP625L8399S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0052.rowP625L8399S4O0 p w inside
  · subst k
    have same : P625L8399S5O0.box = b := Option.some.inj (sourceP625L8399S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0052.rowP625L8399S5O0 p w inside
  · subst k
    have same : P625L8401S0O0.box = b := Option.some.inj (sourceP625L8401S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0052.rowP625L8401S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0052
