import Cloud.Route.Crop.AppliedLinksPart0625Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,1424,0,0),P625L1424S0O0.box),((625,1424,7,0),P625L1424S7O0.box),((625,1424,10,0),P625L1424S10O0.box),((625,1424,16,0),P625L1424S16O0.box),((625,1424,19,0),P625L1424S19O0.box),((625,1424,20,0),P625L1424S20O0.box),((625,1424,21,0),P625L1424S21O0.box),((625,1424,22,0),P625L1424S22O0.box),((625,1424,23,0),P625L1424S23O0.box),((625,1424,24,0),P625L1424S24O0.box),((625,1428,0,0),P625L1428S0O0.box),((625,1428,1,0),P625L1428S1O0.box),((625,1428,2,0),P625L1428S2O0.box),((625,1433,1,0),P625L1433S1O0.box),((625,1440,1,0),P625L1440S1O0.box),((625,1440,2,0),P625L1440S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L1424S0O0 : source (625,1424,0,0) = some P625L1424S0O0.box := by decide +kernel
theorem sourceP625L1424S7O0 : source (625,1424,7,0) = some P625L1424S7O0.box := by decide +kernel
theorem sourceP625L1424S10O0 : source (625,1424,10,0) = some P625L1424S10O0.box := by decide +kernel
theorem sourceP625L1424S16O0 : source (625,1424,16,0) = some P625L1424S16O0.box := by decide +kernel
theorem sourceP625L1424S19O0 : source (625,1424,19,0) = some P625L1424S19O0.box := by decide +kernel
theorem sourceP625L1424S20O0 : source (625,1424,20,0) = some P625L1424S20O0.box := by decide +kernel
theorem sourceP625L1424S21O0 : source (625,1424,21,0) = some P625L1424S21O0.box := by decide +kernel
theorem sourceP625L1424S22O0 : source (625,1424,22,0) = some P625L1424S22O0.box := by decide +kernel
theorem sourceP625L1424S23O0 : source (625,1424,23,0) = some P625L1424S23O0.box := by decide +kernel
theorem sourceP625L1424S24O0 : source (625,1424,24,0) = some P625L1424S24O0.box := by decide +kernel
theorem sourceP625L1428S0O0 : source (625,1428,0,0) = some P625L1428S0O0.box := by decide +kernel
theorem sourceP625L1428S1O0 : source (625,1428,1,0) = some P625L1428S1O0.box := by decide +kernel
theorem sourceP625L1428S2O0 : source (625,1428,2,0) = some P625L1428S2O0.box := by decide +kernel
theorem sourceP625L1433S1O0 : source (625,1433,1,0) = some P625L1433S1O0.box := by decide +kernel
theorem sourceP625L1440S1O0 : source (625,1440,1,0) = some P625L1440S1O0.box := by decide +kernel
theorem sourceP625L1440S2O0 : source (625,1440,2,0) = some P625L1440S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,1424,0,0) ∨ k = (625,1424,7,0) ∨ k = (625,1424,10,0) ∨ k = (625,1424,16,0) ∨ k = (625,1424,19,0) ∨ k = (625,1424,20,0) ∨ k = (625,1424,21,0) ∨ k = (625,1424,22,0) ∨ k = (625,1424,23,0) ∨ k = (625,1424,24,0) ∨ k = (625,1428,0,0) ∨ k = (625,1428,1,0) ∨ k = (625,1428,2,0) ∨ k = (625,1433,1,0) ∨ k = (625,1440,1,0) ∨ k = (625,1440,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L1424S0O0.box = b := Option.some.inj (sourceP625L1424S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0002.rowP625L1424S0O0 p w inside
  · subst k
    have same : P625L1424S7O0.box = b := Option.some.inj (sourceP625L1424S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0002.rowP625L1424S7O0 p w inside
  · subst k
    have same : P625L1424S10O0.box = b := Option.some.inj (sourceP625L1424S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0002.rowP625L1424S10O0 p w inside
  · subst k
    have same : P625L1424S16O0.box = b := Option.some.inj (sourceP625L1424S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0002.rowP625L1424S16O0 p w inside
  · subst k
    have same : P625L1424S19O0.box = b := Option.some.inj (sourceP625L1424S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0002.rowP625L1424S19O0 p w inside
  · subst k
    have same : P625L1424S20O0.box = b := Option.some.inj (sourceP625L1424S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0002.rowP625L1424S20O0 p w inside
  · subst k
    have same : P625L1424S21O0.box = b := Option.some.inj (sourceP625L1424S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0002.rowP625L1424S21O0 p w inside
  · subst k
    have same : P625L1424S22O0.box = b := Option.some.inj (sourceP625L1424S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0002.rowP625L1424S22O0 p w inside
  · subst k
    have same : P625L1424S23O0.box = b := Option.some.inj (sourceP625L1424S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0002.rowP625L1424S23O0 p w inside
  · subst k
    have same : P625L1424S24O0.box = b := Option.some.inj (sourceP625L1424S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0002.rowP625L1424S24O0 p w inside
  · subst k
    have same : P625L1428S0O0.box = b := Option.some.inj (sourceP625L1428S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0002.rowP625L1428S0O0 p w inside
  · subst k
    have same : P625L1428S1O0.box = b := Option.some.inj (sourceP625L1428S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0002.rowP625L1428S1O0 p w inside
  · subst k
    have same : P625L1428S2O0.box = b := Option.some.inj (sourceP625L1428S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0002.rowP625L1428S2O0 p w inside
  · subst k
    have same : P625L1433S1O0.box = b := Option.some.inj (sourceP625L1433S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0002.rowP625L1433S1O0 p w inside
  · subst k
    have same : P625L1440S1O0.box = b := Option.some.inj (sourceP625L1440S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0002.rowP625L1440S1O0 p w inside
  · subst k
    have same : P625L1440S2O0.box = b := Option.some.inj (sourceP625L1440S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0002.rowP625L1440S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0002
