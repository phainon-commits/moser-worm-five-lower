import Cloud.Route.Crop.AppliedLinksPart0625Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,1440,3,0),P625L1440S3O0.box),((625,1440,4,0),P625L1440S4O0.box),((625,1440,5,0),P625L1440S5O0.box),((625,1440,6,0),P625L1440S6O0.box),((625,1440,7,0),P625L1440S7O0.box),((625,1440,8,0),P625L1440S8O0.box),((625,1440,9,0),P625L1440S9O0.box),((625,1446,1,0),P625L1446S1O0.box),((625,1480,0,0),P625L1480S0O0.box),((625,1480,1,0),P625L1480S1O0.box),((625,1480,2,0),P625L1480S2O0.box),((625,1480,3,0),P625L1480S3O0.box),((625,1504,4,0),P625L1504S4O0.box),((625,1515,0,0),P625L1515S0O0.box),((625,1515,1,0),P625L1515S1O0.box),((625,1515,5,0),P625L1515S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L1440S3O0 : source (625,1440,3,0) = some P625L1440S3O0.box := by decide +kernel
theorem sourceP625L1440S4O0 : source (625,1440,4,0) = some P625L1440S4O0.box := by decide +kernel
theorem sourceP625L1440S5O0 : source (625,1440,5,0) = some P625L1440S5O0.box := by decide +kernel
theorem sourceP625L1440S6O0 : source (625,1440,6,0) = some P625L1440S6O0.box := by decide +kernel
theorem sourceP625L1440S7O0 : source (625,1440,7,0) = some P625L1440S7O0.box := by decide +kernel
theorem sourceP625L1440S8O0 : source (625,1440,8,0) = some P625L1440S8O0.box := by decide +kernel
theorem sourceP625L1440S9O0 : source (625,1440,9,0) = some P625L1440S9O0.box := by decide +kernel
theorem sourceP625L1446S1O0 : source (625,1446,1,0) = some P625L1446S1O0.box := by decide +kernel
theorem sourceP625L1480S0O0 : source (625,1480,0,0) = some P625L1480S0O0.box := by decide +kernel
theorem sourceP625L1480S1O0 : source (625,1480,1,0) = some P625L1480S1O0.box := by decide +kernel
theorem sourceP625L1480S2O0 : source (625,1480,2,0) = some P625L1480S2O0.box := by decide +kernel
theorem sourceP625L1480S3O0 : source (625,1480,3,0) = some P625L1480S3O0.box := by decide +kernel
theorem sourceP625L1504S4O0 : source (625,1504,4,0) = some P625L1504S4O0.box := by decide +kernel
theorem sourceP625L1515S0O0 : source (625,1515,0,0) = some P625L1515S0O0.box := by decide +kernel
theorem sourceP625L1515S1O0 : source (625,1515,1,0) = some P625L1515S1O0.box := by decide +kernel
theorem sourceP625L1515S5O0 : source (625,1515,5,0) = some P625L1515S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,1440,3,0) ∨ k = (625,1440,4,0) ∨ k = (625,1440,5,0) ∨ k = (625,1440,6,0) ∨ k = (625,1440,7,0) ∨ k = (625,1440,8,0) ∨ k = (625,1440,9,0) ∨ k = (625,1446,1,0) ∨ k = (625,1480,0,0) ∨ k = (625,1480,1,0) ∨ k = (625,1480,2,0) ∨ k = (625,1480,3,0) ∨ k = (625,1504,4,0) ∨ k = (625,1515,0,0) ∨ k = (625,1515,1,0) ∨ k = (625,1515,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L1440S3O0.box = b := Option.some.inj (sourceP625L1440S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0003.rowP625L1440S3O0 p w inside
  · subst k
    have same : P625L1440S4O0.box = b := Option.some.inj (sourceP625L1440S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0003.rowP625L1440S4O0 p w inside
  · subst k
    have same : P625L1440S5O0.box = b := Option.some.inj (sourceP625L1440S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0003.rowP625L1440S5O0 p w inside
  · subst k
    have same : P625L1440S6O0.box = b := Option.some.inj (sourceP625L1440S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0003.rowP625L1440S6O0 p w inside
  · subst k
    have same : P625L1440S7O0.box = b := Option.some.inj (sourceP625L1440S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0003.rowP625L1440S7O0 p w inside
  · subst k
    have same : P625L1440S8O0.box = b := Option.some.inj (sourceP625L1440S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0003.rowP625L1440S8O0 p w inside
  · subst k
    have same : P625L1440S9O0.box = b := Option.some.inj (sourceP625L1440S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0003.rowP625L1440S9O0 p w inside
  · subst k
    have same : P625L1446S1O0.box = b := Option.some.inj (sourceP625L1446S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0003.rowP625L1446S1O0 p w inside
  · subst k
    have same : P625L1480S0O0.box = b := Option.some.inj (sourceP625L1480S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0003.rowP625L1480S0O0 p w inside
  · subst k
    have same : P625L1480S1O0.box = b := Option.some.inj (sourceP625L1480S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0003.rowP625L1480S1O0 p w inside
  · subst k
    have same : P625L1480S2O0.box = b := Option.some.inj (sourceP625L1480S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0003.rowP625L1480S2O0 p w inside
  · subst k
    have same : P625L1480S3O0.box = b := Option.some.inj (sourceP625L1480S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0003.rowP625L1480S3O0 p w inside
  · subst k
    have same : P625L1504S4O0.box = b := Option.some.inj (sourceP625L1504S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0003.rowP625L1504S4O0 p w inside
  · subst k
    have same : P625L1515S0O0.box = b := Option.some.inj (sourceP625L1515S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0003.rowP625L1515S0O0 p w inside
  · subst k
    have same : P625L1515S1O0.box = b := Option.some.inj (sourceP625L1515S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0003.rowP625L1515S1O0 p w inside
  · subst k
    have same : P625L1515S5O0.box = b := Option.some.inj (sourceP625L1515S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0003.rowP625L1515S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0003
