import Cloud.Route.Crop.AppliedLinksPart0625Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,1415,4,0),P625L1415S4O0.box),((625,1415,6,0),P625L1415S6O0.box),((625,1415,7,0),P625L1415S7O0.box),((625,1415,8,0),P625L1415S8O0.box),((625,1415,10,0),P625L1415S10O0.box),((625,1417,0,0),P625L1417S0O0.box),((625,1421,2,0),P625L1421S2O0.box),((625,1421,3,0),P625L1421S3O0.box),((625,1421,4,0),P625L1421S4O0.box),((625,1421,5,0),P625L1421S5O0.box),((625,1421,6,0),P625L1421S6O0.box),((625,1421,8,0),P625L1421S8O0.box),((625,1421,10,0),P625L1421S10O0.box),((625,1421,12,0),P625L1421S12O0.box),((625,1421,13,0),P625L1421S13O0.box),((625,1421,14,0),P625L1421S14O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L1415S4O0 : source (625,1415,4,0) = some P625L1415S4O0.box := by decide +kernel
theorem sourceP625L1415S6O0 : source (625,1415,6,0) = some P625L1415S6O0.box := by decide +kernel
theorem sourceP625L1415S7O0 : source (625,1415,7,0) = some P625L1415S7O0.box := by decide +kernel
theorem sourceP625L1415S8O0 : source (625,1415,8,0) = some P625L1415S8O0.box := by decide +kernel
theorem sourceP625L1415S10O0 : source (625,1415,10,0) = some P625L1415S10O0.box := by decide +kernel
theorem sourceP625L1417S0O0 : source (625,1417,0,0) = some P625L1417S0O0.box := by decide +kernel
theorem sourceP625L1421S2O0 : source (625,1421,2,0) = some P625L1421S2O0.box := by decide +kernel
theorem sourceP625L1421S3O0 : source (625,1421,3,0) = some P625L1421S3O0.box := by decide +kernel
theorem sourceP625L1421S4O0 : source (625,1421,4,0) = some P625L1421S4O0.box := by decide +kernel
theorem sourceP625L1421S5O0 : source (625,1421,5,0) = some P625L1421S5O0.box := by decide +kernel
theorem sourceP625L1421S6O0 : source (625,1421,6,0) = some P625L1421S6O0.box := by decide +kernel
theorem sourceP625L1421S8O0 : source (625,1421,8,0) = some P625L1421S8O0.box := by decide +kernel
theorem sourceP625L1421S10O0 : source (625,1421,10,0) = some P625L1421S10O0.box := by decide +kernel
theorem sourceP625L1421S12O0 : source (625,1421,12,0) = some P625L1421S12O0.box := by decide +kernel
theorem sourceP625L1421S13O0 : source (625,1421,13,0) = some P625L1421S13O0.box := by decide +kernel
theorem sourceP625L1421S14O0 : source (625,1421,14,0) = some P625L1421S14O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,1415,4,0) ∨ k = (625,1415,6,0) ∨ k = (625,1415,7,0) ∨ k = (625,1415,8,0) ∨ k = (625,1415,10,0) ∨ k = (625,1417,0,0) ∨ k = (625,1421,2,0) ∨ k = (625,1421,3,0) ∨ k = (625,1421,4,0) ∨ k = (625,1421,5,0) ∨ k = (625,1421,6,0) ∨ k = (625,1421,8,0) ∨ k = (625,1421,10,0) ∨ k = (625,1421,12,0) ∨ k = (625,1421,13,0) ∨ k = (625,1421,14,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L1415S4O0.box = b := Option.some.inj (sourceP625L1415S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0001.rowP625L1415S4O0 p w inside
  · subst k
    have same : P625L1415S6O0.box = b := Option.some.inj (sourceP625L1415S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0001.rowP625L1415S6O0 p w inside
  · subst k
    have same : P625L1415S7O0.box = b := Option.some.inj (sourceP625L1415S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0001.rowP625L1415S7O0 p w inside
  · subst k
    have same : P625L1415S8O0.box = b := Option.some.inj (sourceP625L1415S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0001.rowP625L1415S8O0 p w inside
  · subst k
    have same : P625L1415S10O0.box = b := Option.some.inj (sourceP625L1415S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0001.rowP625L1415S10O0 p w inside
  · subst k
    have same : P625L1417S0O0.box = b := Option.some.inj (sourceP625L1417S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0001.rowP625L1417S0O0 p w inside
  · subst k
    have same : P625L1421S2O0.box = b := Option.some.inj (sourceP625L1421S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0001.rowP625L1421S2O0 p w inside
  · subst k
    have same : P625L1421S3O0.box = b := Option.some.inj (sourceP625L1421S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0001.rowP625L1421S3O0 p w inside
  · subst k
    have same : P625L1421S4O0.box = b := Option.some.inj (sourceP625L1421S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0001.rowP625L1421S4O0 p w inside
  · subst k
    have same : P625L1421S5O0.box = b := Option.some.inj (sourceP625L1421S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0001.rowP625L1421S5O0 p w inside
  · subst k
    have same : P625L1421S6O0.box = b := Option.some.inj (sourceP625L1421S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0001.rowP625L1421S6O0 p w inside
  · subst k
    have same : P625L1421S8O0.box = b := Option.some.inj (sourceP625L1421S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0001.rowP625L1421S8O0 p w inside
  · subst k
    have same : P625L1421S10O0.box = b := Option.some.inj (sourceP625L1421S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0001.rowP625L1421S10O0 p w inside
  · subst k
    have same : P625L1421S12O0.box = b := Option.some.inj (sourceP625L1421S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0001.rowP625L1421S12O0 p w inside
  · subst k
    have same : P625L1421S13O0.box = b := Option.some.inj (sourceP625L1421S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0001.rowP625L1421S13O0 p w inside
  · subst k
    have same : P625L1421S14O0.box = b := Option.some.inj (sourceP625L1421S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0001.rowP625L1421S14O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0001
