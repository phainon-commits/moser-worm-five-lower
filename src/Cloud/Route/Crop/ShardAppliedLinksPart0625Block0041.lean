import Cloud.Route.Crop.AppliedLinksPart0625Block0041
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0041
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,5863,21,0),P625L5863S21O0.box),((625,5863,28,0),P625L5863S28O0.box),((625,5866,1,0),P625L5866S1O0.box),((625,5866,4,0),P625L5866S4O0.box),((625,5866,11,0),P625L5866S11O0.box),((625,5866,12,0),P625L5866S12O0.box),((625,5877,10,0),P625L5877S10O0.box),((625,5877,12,0),P625L5877S12O0.box),((625,5877,13,0),P625L5877S13O0.box),((625,5881,0,0),P625L5881S0O0.box),((625,5881,2,0),P625L5881S2O0.box),((625,5887,0,0),P625L5887S0O0.box),((625,5900,0,0),P625L5900S0O0.box),((625,5902,0,0),P625L5902S0O0.box),((625,5902,4,0),P625L5902S4O0.box),((625,5936,2,0),P625L5936S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L5863S21O0 : source (625,5863,21,0) = some P625L5863S21O0.box := by decide +kernel
theorem sourceP625L5863S28O0 : source (625,5863,28,0) = some P625L5863S28O0.box := by decide +kernel
theorem sourceP625L5866S1O0 : source (625,5866,1,0) = some P625L5866S1O0.box := by decide +kernel
theorem sourceP625L5866S4O0 : source (625,5866,4,0) = some P625L5866S4O0.box := by decide +kernel
theorem sourceP625L5866S11O0 : source (625,5866,11,0) = some P625L5866S11O0.box := by decide +kernel
theorem sourceP625L5866S12O0 : source (625,5866,12,0) = some P625L5866S12O0.box := by decide +kernel
theorem sourceP625L5877S10O0 : source (625,5877,10,0) = some P625L5877S10O0.box := by decide +kernel
theorem sourceP625L5877S12O0 : source (625,5877,12,0) = some P625L5877S12O0.box := by decide +kernel
theorem sourceP625L5877S13O0 : source (625,5877,13,0) = some P625L5877S13O0.box := by decide +kernel
theorem sourceP625L5881S0O0 : source (625,5881,0,0) = some P625L5881S0O0.box := by decide +kernel
theorem sourceP625L5881S2O0 : source (625,5881,2,0) = some P625L5881S2O0.box := by decide +kernel
theorem sourceP625L5887S0O0 : source (625,5887,0,0) = some P625L5887S0O0.box := by decide +kernel
theorem sourceP625L5900S0O0 : source (625,5900,0,0) = some P625L5900S0O0.box := by decide +kernel
theorem sourceP625L5902S0O0 : source (625,5902,0,0) = some P625L5902S0O0.box := by decide +kernel
theorem sourceP625L5902S4O0 : source (625,5902,4,0) = some P625L5902S4O0.box := by decide +kernel
theorem sourceP625L5936S2O0 : source (625,5936,2,0) = some P625L5936S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,5863,21,0) ∨ k = (625,5863,28,0) ∨ k = (625,5866,1,0) ∨ k = (625,5866,4,0) ∨ k = (625,5866,11,0) ∨ k = (625,5866,12,0) ∨ k = (625,5877,10,0) ∨ k = (625,5877,12,0) ∨ k = (625,5877,13,0) ∨ k = (625,5881,0,0) ∨ k = (625,5881,2,0) ∨ k = (625,5887,0,0) ∨ k = (625,5900,0,0) ∨ k = (625,5902,0,0) ∨ k = (625,5902,4,0) ∨ k = (625,5936,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L5863S21O0.box = b := Option.some.inj (sourceP625L5863S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0041.rowP625L5863S21O0 p w inside
  · subst k
    have same : P625L5863S28O0.box = b := Option.some.inj (sourceP625L5863S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0041.rowP625L5863S28O0 p w inside
  · subst k
    have same : P625L5866S1O0.box = b := Option.some.inj (sourceP625L5866S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0041.rowP625L5866S1O0 p w inside
  · subst k
    have same : P625L5866S4O0.box = b := Option.some.inj (sourceP625L5866S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0041.rowP625L5866S4O0 p w inside
  · subst k
    have same : P625L5866S11O0.box = b := Option.some.inj (sourceP625L5866S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0041.rowP625L5866S11O0 p w inside
  · subst k
    have same : P625L5866S12O0.box = b := Option.some.inj (sourceP625L5866S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0041.rowP625L5866S12O0 p w inside
  · subst k
    have same : P625L5877S10O0.box = b := Option.some.inj (sourceP625L5877S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0041.rowP625L5877S10O0 p w inside
  · subst k
    have same : P625L5877S12O0.box = b := Option.some.inj (sourceP625L5877S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0041.rowP625L5877S12O0 p w inside
  · subst k
    have same : P625L5877S13O0.box = b := Option.some.inj (sourceP625L5877S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0041.rowP625L5877S13O0 p w inside
  · subst k
    have same : P625L5881S0O0.box = b := Option.some.inj (sourceP625L5881S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0041.rowP625L5881S0O0 p w inside
  · subst k
    have same : P625L5881S2O0.box = b := Option.some.inj (sourceP625L5881S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0041.rowP625L5881S2O0 p w inside
  · subst k
    have same : P625L5887S0O0.box = b := Option.some.inj (sourceP625L5887S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0041.rowP625L5887S0O0 p w inside
  · subst k
    have same : P625L5900S0O0.box = b := Option.some.inj (sourceP625L5900S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0041.rowP625L5900S0O0 p w inside
  · subst k
    have same : P625L5902S0O0.box = b := Option.some.inj (sourceP625L5902S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0041.rowP625L5902S0O0 p w inside
  · subst k
    have same : P625L5902S4O0.box = b := Option.some.inj (sourceP625L5902S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0041.rowP625L5902S4O0 p w inside
  · subst k
    have same : P625L5936S2O0.box = b := Option.some.inj (sourceP625L5936S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0041.rowP625L5936S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0041
