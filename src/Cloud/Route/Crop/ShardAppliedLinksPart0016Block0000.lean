import Cloud.Route.Crop.AppliedLinksPart0016Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0016Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((16,439,0,0),P16L439S0O0.box),((16,439,1,0),P16L439S1O0.box),((16,439,3,0),P16L439S3O0.box),((16,439,4,0),P16L439S4O0.box),((16,567,0,0),P16L567S0O0.box),((16,567,1,0),P16L567S1O0.box),((16,574,0,0),P16L574S0O0.box),((16,574,1,0),P16L574S1O0.box),((16,651,0,0),P16L651S0O0.box),((16,651,1,0),P16L651S1O0.box),((16,651,2,0),P16L651S2O0.box),((16,716,0,0),P16L716S0O0.box),((16,716,2,0),P16L716S2O0.box),((16,716,5,0),P16L716S5O0.box),((16,1113,0,0),P16L1113S0O0.box),((16,1113,2,0),P16L1113S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP16L439S0O0 : source (16,439,0,0) = some P16L439S0O0.box := by decide +kernel
theorem sourceP16L439S1O0 : source (16,439,1,0) = some P16L439S1O0.box := by decide +kernel
theorem sourceP16L439S3O0 : source (16,439,3,0) = some P16L439S3O0.box := by decide +kernel
theorem sourceP16L439S4O0 : source (16,439,4,0) = some P16L439S4O0.box := by decide +kernel
theorem sourceP16L567S0O0 : source (16,567,0,0) = some P16L567S0O0.box := by decide +kernel
theorem sourceP16L567S1O0 : source (16,567,1,0) = some P16L567S1O0.box := by decide +kernel
theorem sourceP16L574S0O0 : source (16,574,0,0) = some P16L574S0O0.box := by decide +kernel
theorem sourceP16L574S1O0 : source (16,574,1,0) = some P16L574S1O0.box := by decide +kernel
theorem sourceP16L651S0O0 : source (16,651,0,0) = some P16L651S0O0.box := by decide +kernel
theorem sourceP16L651S1O0 : source (16,651,1,0) = some P16L651S1O0.box := by decide +kernel
theorem sourceP16L651S2O0 : source (16,651,2,0) = some P16L651S2O0.box := by decide +kernel
theorem sourceP16L716S0O0 : source (16,716,0,0) = some P16L716S0O0.box := by decide +kernel
theorem sourceP16L716S2O0 : source (16,716,2,0) = some P16L716S2O0.box := by decide +kernel
theorem sourceP16L716S5O0 : source (16,716,5,0) = some P16L716S5O0.box := by decide +kernel
theorem sourceP16L1113S0O0 : source (16,1113,0,0) = some P16L1113S0O0.box := by decide +kernel
theorem sourceP16L1113S2O0 : source (16,1113,2,0) = some P16L1113S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (16,439,0,0) ∨ k = (16,439,1,0) ∨ k = (16,439,3,0) ∨ k = (16,439,4,0) ∨ k = (16,567,0,0) ∨ k = (16,567,1,0) ∨ k = (16,574,0,0) ∨ k = (16,574,1,0) ∨ k = (16,651,0,0) ∨ k = (16,651,1,0) ∨ k = (16,651,2,0) ∨ k = (16,716,0,0) ∨ k = (16,716,2,0) ∨ k = (16,716,5,0) ∨ k = (16,1113,0,0) ∨ k = (16,1113,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0016.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P16L439S0O0.box = b := Option.some.inj (sourceP16L439S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0016Block0000.rowP16L439S0O0 p w inside
  · subst k
    have same : P16L439S1O0.box = b := Option.some.inj (sourceP16L439S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0016Block0000.rowP16L439S1O0 p w inside
  · subst k
    have same : P16L439S3O0.box = b := Option.some.inj (sourceP16L439S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0016Block0000.rowP16L439S3O0 p w inside
  · subst k
    have same : P16L439S4O0.box = b := Option.some.inj (sourceP16L439S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0016Block0000.rowP16L439S4O0 p w inside
  · subst k
    have same : P16L567S0O0.box = b := Option.some.inj (sourceP16L567S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0016Block0000.rowP16L567S0O0 p w inside
  · subst k
    have same : P16L567S1O0.box = b := Option.some.inj (sourceP16L567S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0016Block0000.rowP16L567S1O0 p w inside
  · subst k
    have same : P16L574S0O0.box = b := Option.some.inj (sourceP16L574S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0016Block0000.rowP16L574S0O0 p w inside
  · subst k
    have same : P16L574S1O0.box = b := Option.some.inj (sourceP16L574S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0016Block0000.rowP16L574S1O0 p w inside
  · subst k
    have same : P16L651S0O0.box = b := Option.some.inj (sourceP16L651S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0016Block0000.rowP16L651S0O0 p w inside
  · subst k
    have same : P16L651S1O0.box = b := Option.some.inj (sourceP16L651S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0016Block0000.rowP16L651S1O0 p w inside
  · subst k
    have same : P16L651S2O0.box = b := Option.some.inj (sourceP16L651S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0016Block0000.rowP16L651S2O0 p w inside
  · subst k
    have same : P16L716S0O0.box = b := Option.some.inj (sourceP16L716S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0016Block0000.rowP16L716S0O0 p w inside
  · subst k
    have same : P16L716S2O0.box = b := Option.some.inj (sourceP16L716S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0016Block0000.rowP16L716S2O0 p w inside
  · subst k
    have same : P16L716S5O0.box = b := Option.some.inj (sourceP16L716S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0016Block0000.rowP16L716S5O0 p w inside
  · subst k
    have same : P16L1113S0O0.box = b := Option.some.inj (sourceP16L1113S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0016Block0000.rowP16L1113S0O0 p w inside
  · subst k
    have same : P16L1113S2O0.box = b := Option.some.inj (sourceP16L1113S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0016Block0000.rowP16L1113S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0016Block0000
