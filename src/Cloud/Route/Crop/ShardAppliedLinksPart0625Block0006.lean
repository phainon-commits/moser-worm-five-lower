import Cloud.Route.Crop.AppliedLinksPart0625Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,1649,7,0),P625L1649S7O0.box),((625,1655,1,0),P625L1655S1O0.box),((625,1661,3,0),P625L1661S3O0.box),((625,1661,10,0),P625L1661S10O0.box),((625,1685,0,0),P625L1685S0O0.box),((625,1685,1,0),P625L1685S1O0.box),((625,1685,2,0),P625L1685S2O0.box),((625,1685,26,0),P625L1685S26O0.box),((625,1697,1,0),P625L1697S1O0.box),((625,1705,0,0),P625L1705S0O0.box),((625,1705,1,0),P625L1705S1O0.box),((625,1705,2,0),P625L1705S2O0.box),((625,1705,3,0),P625L1705S3O0.box),((625,1710,4,0),P625L1710S4O0.box),((625,1710,5,0),P625L1710S5O0.box),((625,1710,14,0),P625L1710S14O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L1649S7O0 : source (625,1649,7,0) = some P625L1649S7O0.box := by decide +kernel
theorem sourceP625L1655S1O0 : source (625,1655,1,0) = some P625L1655S1O0.box := by decide +kernel
theorem sourceP625L1661S3O0 : source (625,1661,3,0) = some P625L1661S3O0.box := by decide +kernel
theorem sourceP625L1661S10O0 : source (625,1661,10,0) = some P625L1661S10O0.box := by decide +kernel
theorem sourceP625L1685S0O0 : source (625,1685,0,0) = some P625L1685S0O0.box := by decide +kernel
theorem sourceP625L1685S1O0 : source (625,1685,1,0) = some P625L1685S1O0.box := by decide +kernel
theorem sourceP625L1685S2O0 : source (625,1685,2,0) = some P625L1685S2O0.box := by decide +kernel
theorem sourceP625L1685S26O0 : source (625,1685,26,0) = some P625L1685S26O0.box := by decide +kernel
theorem sourceP625L1697S1O0 : source (625,1697,1,0) = some P625L1697S1O0.box := by decide +kernel
theorem sourceP625L1705S0O0 : source (625,1705,0,0) = some P625L1705S0O0.box := by decide +kernel
theorem sourceP625L1705S1O0 : source (625,1705,1,0) = some P625L1705S1O0.box := by decide +kernel
theorem sourceP625L1705S2O0 : source (625,1705,2,0) = some P625L1705S2O0.box := by decide +kernel
theorem sourceP625L1705S3O0 : source (625,1705,3,0) = some P625L1705S3O0.box := by decide +kernel
theorem sourceP625L1710S4O0 : source (625,1710,4,0) = some P625L1710S4O0.box := by decide +kernel
theorem sourceP625L1710S5O0 : source (625,1710,5,0) = some P625L1710S5O0.box := by decide +kernel
theorem sourceP625L1710S14O0 : source (625,1710,14,0) = some P625L1710S14O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,1649,7,0) ∨ k = (625,1655,1,0) ∨ k = (625,1661,3,0) ∨ k = (625,1661,10,0) ∨ k = (625,1685,0,0) ∨ k = (625,1685,1,0) ∨ k = (625,1685,2,0) ∨ k = (625,1685,26,0) ∨ k = (625,1697,1,0) ∨ k = (625,1705,0,0) ∨ k = (625,1705,1,0) ∨ k = (625,1705,2,0) ∨ k = (625,1705,3,0) ∨ k = (625,1710,4,0) ∨ k = (625,1710,5,0) ∨ k = (625,1710,14,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L1649S7O0.box = b := Option.some.inj (sourceP625L1649S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0006.rowP625L1649S7O0 p w inside
  · subst k
    have same : P625L1655S1O0.box = b := Option.some.inj (sourceP625L1655S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0006.rowP625L1655S1O0 p w inside
  · subst k
    have same : P625L1661S3O0.box = b := Option.some.inj (sourceP625L1661S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0006.rowP625L1661S3O0 p w inside
  · subst k
    have same : P625L1661S10O0.box = b := Option.some.inj (sourceP625L1661S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0006.rowP625L1661S10O0 p w inside
  · subst k
    have same : P625L1685S0O0.box = b := Option.some.inj (sourceP625L1685S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0006.rowP625L1685S0O0 p w inside
  · subst k
    have same : P625L1685S1O0.box = b := Option.some.inj (sourceP625L1685S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0006.rowP625L1685S1O0 p w inside
  · subst k
    have same : P625L1685S2O0.box = b := Option.some.inj (sourceP625L1685S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0006.rowP625L1685S2O0 p w inside
  · subst k
    have same : P625L1685S26O0.box = b := Option.some.inj (sourceP625L1685S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0006.rowP625L1685S26O0 p w inside
  · subst k
    have same : P625L1697S1O0.box = b := Option.some.inj (sourceP625L1697S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0006.rowP625L1697S1O0 p w inside
  · subst k
    have same : P625L1705S0O0.box = b := Option.some.inj (sourceP625L1705S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0006.rowP625L1705S0O0 p w inside
  · subst k
    have same : P625L1705S1O0.box = b := Option.some.inj (sourceP625L1705S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0006.rowP625L1705S1O0 p w inside
  · subst k
    have same : P625L1705S2O0.box = b := Option.some.inj (sourceP625L1705S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0006.rowP625L1705S2O0 p w inside
  · subst k
    have same : P625L1705S3O0.box = b := Option.some.inj (sourceP625L1705S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0006.rowP625L1705S3O0 p w inside
  · subst k
    have same : P625L1710S4O0.box = b := Option.some.inj (sourceP625L1710S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0006.rowP625L1710S4O0 p w inside
  · subst k
    have same : P625L1710S5O0.box = b := Option.some.inj (sourceP625L1710S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0006.rowP625L1710S5O0 p w inside
  · subst k
    have same : P625L1710S14O0.box = b := Option.some.inj (sourceP625L1710S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0006.rowP625L1710S14O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0006
