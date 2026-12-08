import Cloud.Route.Crop.AppliedLinksPart0625Block0010
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,1845,4,0),P625L1845S4O0.box),((625,1847,0,0),P625L1847S0O0.box),((625,1847,5,0),P625L1847S5O0.box),((625,1847,7,0),P625L1847S7O0.box),((625,1847,9,0),P625L1847S9O0.box),((625,1847,10,0),P625L1847S10O0.box),((625,1847,11,0),P625L1847S11O0.box),((625,1847,12,0),P625L1847S12O0.box),((625,1847,13,0),P625L1847S13O0.box),((625,1847,16,0),P625L1847S16O0.box),((625,1847,17,0),P625L1847S17O0.box),((625,1847,19,0),P625L1847S19O0.box),((625,1847,21,0),P625L1847S21O0.box),((625,1894,1,0),P625L1894S1O0.box),((625,1894,3,0),P625L1894S3O0.box),((625,1905,0,0),P625L1905S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L1845S4O0 : source (625,1845,4,0) = some P625L1845S4O0.box := by decide +kernel
theorem sourceP625L1847S0O0 : source (625,1847,0,0) = some P625L1847S0O0.box := by decide +kernel
theorem sourceP625L1847S5O0 : source (625,1847,5,0) = some P625L1847S5O0.box := by decide +kernel
theorem sourceP625L1847S7O0 : source (625,1847,7,0) = some P625L1847S7O0.box := by decide +kernel
theorem sourceP625L1847S9O0 : source (625,1847,9,0) = some P625L1847S9O0.box := by decide +kernel
theorem sourceP625L1847S10O0 : source (625,1847,10,0) = some P625L1847S10O0.box := by decide +kernel
theorem sourceP625L1847S11O0 : source (625,1847,11,0) = some P625L1847S11O0.box := by decide +kernel
theorem sourceP625L1847S12O0 : source (625,1847,12,0) = some P625L1847S12O0.box := by decide +kernel
theorem sourceP625L1847S13O0 : source (625,1847,13,0) = some P625L1847S13O0.box := by decide +kernel
theorem sourceP625L1847S16O0 : source (625,1847,16,0) = some P625L1847S16O0.box := by decide +kernel
theorem sourceP625L1847S17O0 : source (625,1847,17,0) = some P625L1847S17O0.box := by decide +kernel
theorem sourceP625L1847S19O0 : source (625,1847,19,0) = some P625L1847S19O0.box := by decide +kernel
theorem sourceP625L1847S21O0 : source (625,1847,21,0) = some P625L1847S21O0.box := by decide +kernel
theorem sourceP625L1894S1O0 : source (625,1894,1,0) = some P625L1894S1O0.box := by decide +kernel
theorem sourceP625L1894S3O0 : source (625,1894,3,0) = some P625L1894S3O0.box := by decide +kernel
theorem sourceP625L1905S0O0 : source (625,1905,0,0) = some P625L1905S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,1845,4,0) ∨ k = (625,1847,0,0) ∨ k = (625,1847,5,0) ∨ k = (625,1847,7,0) ∨ k = (625,1847,9,0) ∨ k = (625,1847,10,0) ∨ k = (625,1847,11,0) ∨ k = (625,1847,12,0) ∨ k = (625,1847,13,0) ∨ k = (625,1847,16,0) ∨ k = (625,1847,17,0) ∨ k = (625,1847,19,0) ∨ k = (625,1847,21,0) ∨ k = (625,1894,1,0) ∨ k = (625,1894,3,0) ∨ k = (625,1905,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L1845S4O0.box = b := Option.some.inj (sourceP625L1845S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0010.rowP625L1845S4O0 p w inside
  · subst k
    have same : P625L1847S0O0.box = b := Option.some.inj (sourceP625L1847S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0010.rowP625L1847S0O0 p w inside
  · subst k
    have same : P625L1847S5O0.box = b := Option.some.inj (sourceP625L1847S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0010.rowP625L1847S5O0 p w inside
  · subst k
    have same : P625L1847S7O0.box = b := Option.some.inj (sourceP625L1847S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0010.rowP625L1847S7O0 p w inside
  · subst k
    have same : P625L1847S9O0.box = b := Option.some.inj (sourceP625L1847S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0010.rowP625L1847S9O0 p w inside
  · subst k
    have same : P625L1847S10O0.box = b := Option.some.inj (sourceP625L1847S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0010.rowP625L1847S10O0 p w inside
  · subst k
    have same : P625L1847S11O0.box = b := Option.some.inj (sourceP625L1847S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0010.rowP625L1847S11O0 p w inside
  · subst k
    have same : P625L1847S12O0.box = b := Option.some.inj (sourceP625L1847S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0010.rowP625L1847S12O0 p w inside
  · subst k
    have same : P625L1847S13O0.box = b := Option.some.inj (sourceP625L1847S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0010.rowP625L1847S13O0 p w inside
  · subst k
    have same : P625L1847S16O0.box = b := Option.some.inj (sourceP625L1847S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0010.rowP625L1847S16O0 p w inside
  · subst k
    have same : P625L1847S17O0.box = b := Option.some.inj (sourceP625L1847S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0010.rowP625L1847S17O0 p w inside
  · subst k
    have same : P625L1847S19O0.box = b := Option.some.inj (sourceP625L1847S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0010.rowP625L1847S19O0 p w inside
  · subst k
    have same : P625L1847S21O0.box = b := Option.some.inj (sourceP625L1847S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0010.rowP625L1847S21O0 p w inside
  · subst k
    have same : P625L1894S1O0.box = b := Option.some.inj (sourceP625L1894S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0010.rowP625L1894S1O0 p w inside
  · subst k
    have same : P625L1894S3O0.box = b := Option.some.inj (sourceP625L1894S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0010.rowP625L1894S3O0 p w inside
  · subst k
    have same : P625L1905S0O0.box = b := Option.some.inj (sourceP625L1905S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0010.rowP625L1905S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0010
