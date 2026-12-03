import Cloud.Route.Crop.AppliedLinksPart0625Block0040
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0040
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,5833,0,0),P625L5833S0O0.box),((625,5833,1,0),P625L5833S1O0.box),((625,5833,3,0),P625L5833S3O0.box),((625,5844,5,0),P625L5844S5O0.box),((625,5844,10,0),P625L5844S10O0.box),((625,5844,11,0),P625L5844S11O0.box),((625,5844,14,0),P625L5844S14O0.box),((625,5844,15,0),P625L5844S15O0.box),((625,5844,18,0),P625L5844S18O0.box),((625,5844,19,0),P625L5844S19O0.box),((625,5844,24,0),P625L5844S24O0.box),((625,5844,25,0),P625L5844S25O0.box),((625,5862,5,0),P625L5862S5O0.box),((625,5863,8,0),P625L5863S8O0.box),((625,5863,9,0),P625L5863S9O0.box),((625,5863,10,0),P625L5863S10O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L5833S0O0 : source (625,5833,0,0) = some P625L5833S0O0.box := by decide +kernel
theorem sourceP625L5833S1O0 : source (625,5833,1,0) = some P625L5833S1O0.box := by decide +kernel
theorem sourceP625L5833S3O0 : source (625,5833,3,0) = some P625L5833S3O0.box := by decide +kernel
theorem sourceP625L5844S5O0 : source (625,5844,5,0) = some P625L5844S5O0.box := by decide +kernel
theorem sourceP625L5844S10O0 : source (625,5844,10,0) = some P625L5844S10O0.box := by decide +kernel
theorem sourceP625L5844S11O0 : source (625,5844,11,0) = some P625L5844S11O0.box := by decide +kernel
theorem sourceP625L5844S14O0 : source (625,5844,14,0) = some P625L5844S14O0.box := by decide +kernel
theorem sourceP625L5844S15O0 : source (625,5844,15,0) = some P625L5844S15O0.box := by decide +kernel
theorem sourceP625L5844S18O0 : source (625,5844,18,0) = some P625L5844S18O0.box := by decide +kernel
theorem sourceP625L5844S19O0 : source (625,5844,19,0) = some P625L5844S19O0.box := by decide +kernel
theorem sourceP625L5844S24O0 : source (625,5844,24,0) = some P625L5844S24O0.box := by decide +kernel
theorem sourceP625L5844S25O0 : source (625,5844,25,0) = some P625L5844S25O0.box := by decide +kernel
theorem sourceP625L5862S5O0 : source (625,5862,5,0) = some P625L5862S5O0.box := by decide +kernel
theorem sourceP625L5863S8O0 : source (625,5863,8,0) = some P625L5863S8O0.box := by decide +kernel
theorem sourceP625L5863S9O0 : source (625,5863,9,0) = some P625L5863S9O0.box := by decide +kernel
theorem sourceP625L5863S10O0 : source (625,5863,10,0) = some P625L5863S10O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,5833,0,0) ∨ k = (625,5833,1,0) ∨ k = (625,5833,3,0) ∨ k = (625,5844,5,0) ∨ k = (625,5844,10,0) ∨ k = (625,5844,11,0) ∨ k = (625,5844,14,0) ∨ k = (625,5844,15,0) ∨ k = (625,5844,18,0) ∨ k = (625,5844,19,0) ∨ k = (625,5844,24,0) ∨ k = (625,5844,25,0) ∨ k = (625,5862,5,0) ∨ k = (625,5863,8,0) ∨ k = (625,5863,9,0) ∨ k = (625,5863,10,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L5833S0O0.box = b := Option.some.inj (sourceP625L5833S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0040.rowP625L5833S0O0 p w inside
  · subst k
    have same : P625L5833S1O0.box = b := Option.some.inj (sourceP625L5833S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0040.rowP625L5833S1O0 p w inside
  · subst k
    have same : P625L5833S3O0.box = b := Option.some.inj (sourceP625L5833S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0040.rowP625L5833S3O0 p w inside
  · subst k
    have same : P625L5844S5O0.box = b := Option.some.inj (sourceP625L5844S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0040.rowP625L5844S5O0 p w inside
  · subst k
    have same : P625L5844S10O0.box = b := Option.some.inj (sourceP625L5844S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0040.rowP625L5844S10O0 p w inside
  · subst k
    have same : P625L5844S11O0.box = b := Option.some.inj (sourceP625L5844S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0040.rowP625L5844S11O0 p w inside
  · subst k
    have same : P625L5844S14O0.box = b := Option.some.inj (sourceP625L5844S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0040.rowP625L5844S14O0 p w inside
  · subst k
    have same : P625L5844S15O0.box = b := Option.some.inj (sourceP625L5844S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0040.rowP625L5844S15O0 p w inside
  · subst k
    have same : P625L5844S18O0.box = b := Option.some.inj (sourceP625L5844S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0040.rowP625L5844S18O0 p w inside
  · subst k
    have same : P625L5844S19O0.box = b := Option.some.inj (sourceP625L5844S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0040.rowP625L5844S19O0 p w inside
  · subst k
    have same : P625L5844S24O0.box = b := Option.some.inj (sourceP625L5844S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0040.rowP625L5844S24O0 p w inside
  · subst k
    have same : P625L5844S25O0.box = b := Option.some.inj (sourceP625L5844S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0040.rowP625L5844S25O0 p w inside
  · subst k
    have same : P625L5862S5O0.box = b := Option.some.inj (sourceP625L5862S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0040.rowP625L5862S5O0 p w inside
  · subst k
    have same : P625L5863S8O0.box = b := Option.some.inj (sourceP625L5863S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0040.rowP625L5863S8O0 p w inside
  · subst k
    have same : P625L5863S9O0.box = b := Option.some.inj (sourceP625L5863S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0040.rowP625L5863S9O0 p w inside
  · subst k
    have same : P625L5863S10O0.box = b := Option.some.inj (sourceP625L5863S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0040.rowP625L5863S10O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0040
