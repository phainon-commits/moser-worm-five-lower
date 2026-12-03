import Cloud.Route.Crop.AppliedLinksPart0625Block0046
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0046
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,7609,17,0),P625L7609S17O0.box),((625,7609,18,0),P625L7609S18O0.box),((625,7609,19,0),P625L7609S19O0.box),((625,7609,20,0),P625L7609S20O0.box),((625,7609,21,0),P625L7609S21O0.box),((625,7609,22,0),P625L7609S22O0.box),((625,7609,23,0),P625L7609S23O0.box),((625,7609,24,0),P625L7609S24O0.box),((625,7609,25,0),P625L7609S25O0.box),((625,7609,26,0),P625L7609S26O0.box),((625,7612,1,0),P625L7612S1O0.box),((625,7612,4,0),P625L7612S4O0.box),((625,7612,5,0),P625L7612S5O0.box),((625,7612,9,0),P625L7612S9O0.box),((625,7612,10,0),P625L7612S10O0.box),((625,7612,11,0),P625L7612S11O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L7609S17O0 : source (625,7609,17,0) = some P625L7609S17O0.box := by decide +kernel
theorem sourceP625L7609S18O0 : source (625,7609,18,0) = some P625L7609S18O0.box := by decide +kernel
theorem sourceP625L7609S19O0 : source (625,7609,19,0) = some P625L7609S19O0.box := by decide +kernel
theorem sourceP625L7609S20O0 : source (625,7609,20,0) = some P625L7609S20O0.box := by decide +kernel
theorem sourceP625L7609S21O0 : source (625,7609,21,0) = some P625L7609S21O0.box := by decide +kernel
theorem sourceP625L7609S22O0 : source (625,7609,22,0) = some P625L7609S22O0.box := by decide +kernel
theorem sourceP625L7609S23O0 : source (625,7609,23,0) = some P625L7609S23O0.box := by decide +kernel
theorem sourceP625L7609S24O0 : source (625,7609,24,0) = some P625L7609S24O0.box := by decide +kernel
theorem sourceP625L7609S25O0 : source (625,7609,25,0) = some P625L7609S25O0.box := by decide +kernel
theorem sourceP625L7609S26O0 : source (625,7609,26,0) = some P625L7609S26O0.box := by decide +kernel
theorem sourceP625L7612S1O0 : source (625,7612,1,0) = some P625L7612S1O0.box := by decide +kernel
theorem sourceP625L7612S4O0 : source (625,7612,4,0) = some P625L7612S4O0.box := by decide +kernel
theorem sourceP625L7612S5O0 : source (625,7612,5,0) = some P625L7612S5O0.box := by decide +kernel
theorem sourceP625L7612S9O0 : source (625,7612,9,0) = some P625L7612S9O0.box := by decide +kernel
theorem sourceP625L7612S10O0 : source (625,7612,10,0) = some P625L7612S10O0.box := by decide +kernel
theorem sourceP625L7612S11O0 : source (625,7612,11,0) = some P625L7612S11O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,7609,17,0) ∨ k = (625,7609,18,0) ∨ k = (625,7609,19,0) ∨ k = (625,7609,20,0) ∨ k = (625,7609,21,0) ∨ k = (625,7609,22,0) ∨ k = (625,7609,23,0) ∨ k = (625,7609,24,0) ∨ k = (625,7609,25,0) ∨ k = (625,7609,26,0) ∨ k = (625,7612,1,0) ∨ k = (625,7612,4,0) ∨ k = (625,7612,5,0) ∨ k = (625,7612,9,0) ∨ k = (625,7612,10,0) ∨ k = (625,7612,11,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L7609S17O0.box = b := Option.some.inj (sourceP625L7609S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0046.rowP625L7609S17O0 p w inside
  · subst k
    have same : P625L7609S18O0.box = b := Option.some.inj (sourceP625L7609S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0046.rowP625L7609S18O0 p w inside
  · subst k
    have same : P625L7609S19O0.box = b := Option.some.inj (sourceP625L7609S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0046.rowP625L7609S19O0 p w inside
  · subst k
    have same : P625L7609S20O0.box = b := Option.some.inj (sourceP625L7609S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0046.rowP625L7609S20O0 p w inside
  · subst k
    have same : P625L7609S21O0.box = b := Option.some.inj (sourceP625L7609S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0046.rowP625L7609S21O0 p w inside
  · subst k
    have same : P625L7609S22O0.box = b := Option.some.inj (sourceP625L7609S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0046.rowP625L7609S22O0 p w inside
  · subst k
    have same : P625L7609S23O0.box = b := Option.some.inj (sourceP625L7609S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0046.rowP625L7609S23O0 p w inside
  · subst k
    have same : P625L7609S24O0.box = b := Option.some.inj (sourceP625L7609S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0046.rowP625L7609S24O0 p w inside
  · subst k
    have same : P625L7609S25O0.box = b := Option.some.inj (sourceP625L7609S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0046.rowP625L7609S25O0 p w inside
  · subst k
    have same : P625L7609S26O0.box = b := Option.some.inj (sourceP625L7609S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0046.rowP625L7609S26O0 p w inside
  · subst k
    have same : P625L7612S1O0.box = b := Option.some.inj (sourceP625L7612S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0046.rowP625L7612S1O0 p w inside
  · subst k
    have same : P625L7612S4O0.box = b := Option.some.inj (sourceP625L7612S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0046.rowP625L7612S4O0 p w inside
  · subst k
    have same : P625L7612S5O0.box = b := Option.some.inj (sourceP625L7612S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0046.rowP625L7612S5O0 p w inside
  · subst k
    have same : P625L7612S9O0.box = b := Option.some.inj (sourceP625L7612S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0046.rowP625L7612S9O0 p w inside
  · subst k
    have same : P625L7612S10O0.box = b := Option.some.inj (sourceP625L7612S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0046.rowP625L7612S10O0 p w inside
  · subst k
    have same : P625L7612S11O0.box = b := Option.some.inj (sourceP625L7612S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0046.rowP625L7612S11O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0046
