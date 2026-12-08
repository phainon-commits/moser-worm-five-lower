import Cloud.Route.Crop.AppliedLinksPart0625Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,1515,6,0),P625L1515S6O0.box),((625,1515,8,0),P625L1515S8O0.box),((625,1515,10,0),P625L1515S10O0.box),((625,1515,12,0),P625L1515S12O0.box),((625,1515,14,0),P625L1515S14O0.box),((625,1515,15,0),P625L1515S15O0.box),((625,1515,16,0),P625L1515S16O0.box),((625,1515,17,0),P625L1515S17O0.box),((625,1515,18,0),P625L1515S18O0.box),((625,1565,0,0),P625L1565S0O0.box),((625,1582,0,0),P625L1582S0O0.box),((625,1589,5,0),P625L1589S5O0.box),((625,1589,6,0),P625L1589S6O0.box),((625,1592,0,0),P625L1592S0O0.box),((625,1615,2,0),P625L1615S2O0.box),((625,1615,4,0),P625L1615S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L1515S6O0 : source (625,1515,6,0) = some P625L1515S6O0.box := by decide +kernel
theorem sourceP625L1515S8O0 : source (625,1515,8,0) = some P625L1515S8O0.box := by decide +kernel
theorem sourceP625L1515S10O0 : source (625,1515,10,0) = some P625L1515S10O0.box := by decide +kernel
theorem sourceP625L1515S12O0 : source (625,1515,12,0) = some P625L1515S12O0.box := by decide +kernel
theorem sourceP625L1515S14O0 : source (625,1515,14,0) = some P625L1515S14O0.box := by decide +kernel
theorem sourceP625L1515S15O0 : source (625,1515,15,0) = some P625L1515S15O0.box := by decide +kernel
theorem sourceP625L1515S16O0 : source (625,1515,16,0) = some P625L1515S16O0.box := by decide +kernel
theorem sourceP625L1515S17O0 : source (625,1515,17,0) = some P625L1515S17O0.box := by decide +kernel
theorem sourceP625L1515S18O0 : source (625,1515,18,0) = some P625L1515S18O0.box := by decide +kernel
theorem sourceP625L1565S0O0 : source (625,1565,0,0) = some P625L1565S0O0.box := by decide +kernel
theorem sourceP625L1582S0O0 : source (625,1582,0,0) = some P625L1582S0O0.box := by decide +kernel
theorem sourceP625L1589S5O0 : source (625,1589,5,0) = some P625L1589S5O0.box := by decide +kernel
theorem sourceP625L1589S6O0 : source (625,1589,6,0) = some P625L1589S6O0.box := by decide +kernel
theorem sourceP625L1592S0O0 : source (625,1592,0,0) = some P625L1592S0O0.box := by decide +kernel
theorem sourceP625L1615S2O0 : source (625,1615,2,0) = some P625L1615S2O0.box := by decide +kernel
theorem sourceP625L1615S4O0 : source (625,1615,4,0) = some P625L1615S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,1515,6,0) ∨ k = (625,1515,8,0) ∨ k = (625,1515,10,0) ∨ k = (625,1515,12,0) ∨ k = (625,1515,14,0) ∨ k = (625,1515,15,0) ∨ k = (625,1515,16,0) ∨ k = (625,1515,17,0) ∨ k = (625,1515,18,0) ∨ k = (625,1565,0,0) ∨ k = (625,1582,0,0) ∨ k = (625,1589,5,0) ∨ k = (625,1589,6,0) ∨ k = (625,1592,0,0) ∨ k = (625,1615,2,0) ∨ k = (625,1615,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L1515S6O0.box = b := Option.some.inj (sourceP625L1515S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0004.rowP625L1515S6O0 p w inside
  · subst k
    have same : P625L1515S8O0.box = b := Option.some.inj (sourceP625L1515S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0004.rowP625L1515S8O0 p w inside
  · subst k
    have same : P625L1515S10O0.box = b := Option.some.inj (sourceP625L1515S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0004.rowP625L1515S10O0 p w inside
  · subst k
    have same : P625L1515S12O0.box = b := Option.some.inj (sourceP625L1515S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0004.rowP625L1515S12O0 p w inside
  · subst k
    have same : P625L1515S14O0.box = b := Option.some.inj (sourceP625L1515S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0004.rowP625L1515S14O0 p w inside
  · subst k
    have same : P625L1515S15O0.box = b := Option.some.inj (sourceP625L1515S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0004.rowP625L1515S15O0 p w inside
  · subst k
    have same : P625L1515S16O0.box = b := Option.some.inj (sourceP625L1515S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0004.rowP625L1515S16O0 p w inside
  · subst k
    have same : P625L1515S17O0.box = b := Option.some.inj (sourceP625L1515S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0004.rowP625L1515S17O0 p w inside
  · subst k
    have same : P625L1515S18O0.box = b := Option.some.inj (sourceP625L1515S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0004.rowP625L1515S18O0 p w inside
  · subst k
    have same : P625L1565S0O0.box = b := Option.some.inj (sourceP625L1565S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0004.rowP625L1565S0O0 p w inside
  · subst k
    have same : P625L1582S0O0.box = b := Option.some.inj (sourceP625L1582S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0004.rowP625L1582S0O0 p w inside
  · subst k
    have same : P625L1589S5O0.box = b := Option.some.inj (sourceP625L1589S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0004.rowP625L1589S5O0 p w inside
  · subst k
    have same : P625L1589S6O0.box = b := Option.some.inj (sourceP625L1589S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0004.rowP625L1589S6O0 p w inside
  · subst k
    have same : P625L1592S0O0.box = b := Option.some.inj (sourceP625L1592S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0004.rowP625L1592S0O0 p w inside
  · subst k
    have same : P625L1615S2O0.box = b := Option.some.inj (sourceP625L1615S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0004.rowP625L1615S2O0 p w inside
  · subst k
    have same : P625L1615S4O0.box = b := Option.some.inj (sourceP625L1615S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0004.rowP625L1615S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0004
