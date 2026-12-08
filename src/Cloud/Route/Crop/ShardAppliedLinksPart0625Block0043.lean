import Cloud.Route.Crop.AppliedLinksPart0625Block0043
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0043
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,6428,2,0),P625L6428S2O0.box),((625,6428,7,0),P625L6428S7O0.box),((625,6428,12,0),P625L6428S12O0.box),((625,6436,1,0),P625L6436S1O0.box),((625,6436,2,0),P625L6436S2O0.box),((625,6436,4,0),P625L6436S4O0.box),((625,6437,0,0),P625L6437S0O0.box),((625,6437,1,0),P625L6437S1O0.box),((625,6437,10,0),P625L6437S10O0.box),((625,6437,11,0),P625L6437S11O0.box),((625,6454,0,0),P625L6454S0O0.box),((625,6467,1,0),P625L6467S1O0.box),((625,6476,12,0),P625L6476S12O0.box),((625,6481,7,0),P625L6481S7O0.box),((625,6484,11,0),P625L6484S11O0.box),((625,6487,4,0),P625L6487S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L6428S2O0 : source (625,6428,2,0) = some P625L6428S2O0.box := by decide +kernel
theorem sourceP625L6428S7O0 : source (625,6428,7,0) = some P625L6428S7O0.box := by decide +kernel
theorem sourceP625L6428S12O0 : source (625,6428,12,0) = some P625L6428S12O0.box := by decide +kernel
theorem sourceP625L6436S1O0 : source (625,6436,1,0) = some P625L6436S1O0.box := by decide +kernel
theorem sourceP625L6436S2O0 : source (625,6436,2,0) = some P625L6436S2O0.box := by decide +kernel
theorem sourceP625L6436S4O0 : source (625,6436,4,0) = some P625L6436S4O0.box := by decide +kernel
theorem sourceP625L6437S0O0 : source (625,6437,0,0) = some P625L6437S0O0.box := by decide +kernel
theorem sourceP625L6437S1O0 : source (625,6437,1,0) = some P625L6437S1O0.box := by decide +kernel
theorem sourceP625L6437S10O0 : source (625,6437,10,0) = some P625L6437S10O0.box := by decide +kernel
theorem sourceP625L6437S11O0 : source (625,6437,11,0) = some P625L6437S11O0.box := by decide +kernel
theorem sourceP625L6454S0O0 : source (625,6454,0,0) = some P625L6454S0O0.box := by decide +kernel
theorem sourceP625L6467S1O0 : source (625,6467,1,0) = some P625L6467S1O0.box := by decide +kernel
theorem sourceP625L6476S12O0 : source (625,6476,12,0) = some P625L6476S12O0.box := by decide +kernel
theorem sourceP625L6481S7O0 : source (625,6481,7,0) = some P625L6481S7O0.box := by decide +kernel
theorem sourceP625L6484S11O0 : source (625,6484,11,0) = some P625L6484S11O0.box := by decide +kernel
theorem sourceP625L6487S4O0 : source (625,6487,4,0) = some P625L6487S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,6428,2,0) ∨ k = (625,6428,7,0) ∨ k = (625,6428,12,0) ∨ k = (625,6436,1,0) ∨ k = (625,6436,2,0) ∨ k = (625,6436,4,0) ∨ k = (625,6437,0,0) ∨ k = (625,6437,1,0) ∨ k = (625,6437,10,0) ∨ k = (625,6437,11,0) ∨ k = (625,6454,0,0) ∨ k = (625,6467,1,0) ∨ k = (625,6476,12,0) ∨ k = (625,6481,7,0) ∨ k = (625,6484,11,0) ∨ k = (625,6487,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L6428S2O0.box = b := Option.some.inj (sourceP625L6428S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0043.rowP625L6428S2O0 p w inside
  · subst k
    have same : P625L6428S7O0.box = b := Option.some.inj (sourceP625L6428S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0043.rowP625L6428S7O0 p w inside
  · subst k
    have same : P625L6428S12O0.box = b := Option.some.inj (sourceP625L6428S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0043.rowP625L6428S12O0 p w inside
  · subst k
    have same : P625L6436S1O0.box = b := Option.some.inj (sourceP625L6436S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0043.rowP625L6436S1O0 p w inside
  · subst k
    have same : P625L6436S2O0.box = b := Option.some.inj (sourceP625L6436S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0043.rowP625L6436S2O0 p w inside
  · subst k
    have same : P625L6436S4O0.box = b := Option.some.inj (sourceP625L6436S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0043.rowP625L6436S4O0 p w inside
  · subst k
    have same : P625L6437S0O0.box = b := Option.some.inj (sourceP625L6437S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0043.rowP625L6437S0O0 p w inside
  · subst k
    have same : P625L6437S1O0.box = b := Option.some.inj (sourceP625L6437S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0043.rowP625L6437S1O0 p w inside
  · subst k
    have same : P625L6437S10O0.box = b := Option.some.inj (sourceP625L6437S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0043.rowP625L6437S10O0 p w inside
  · subst k
    have same : P625L6437S11O0.box = b := Option.some.inj (sourceP625L6437S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0043.rowP625L6437S11O0 p w inside
  · subst k
    have same : P625L6454S0O0.box = b := Option.some.inj (sourceP625L6454S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0043.rowP625L6454S0O0 p w inside
  · subst k
    have same : P625L6467S1O0.box = b := Option.some.inj (sourceP625L6467S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0043.rowP625L6467S1O0 p w inside
  · subst k
    have same : P625L6476S12O0.box = b := Option.some.inj (sourceP625L6476S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0043.rowP625L6476S12O0 p w inside
  · subst k
    have same : P625L6481S7O0.box = b := Option.some.inj (sourceP625L6481S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0043.rowP625L6481S7O0 p w inside
  · subst k
    have same : P625L6484S11O0.box = b := Option.some.inj (sourceP625L6484S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0043.rowP625L6484S11O0 p w inside
  · subst k
    have same : P625L6487S4O0.box = b := Option.some.inj (sourceP625L6487S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0043.rowP625L6487S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0043
