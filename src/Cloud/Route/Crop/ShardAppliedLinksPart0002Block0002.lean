import Cloud.Route.Crop.AppliedLinksPart0002Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0002Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((2,553,3,0),P2L553S3O0.box),((2,553,4,0),P2L553S4O0.box),((2,553,5,0),P2L553S5O0.box),((2,553,6,0),P2L553S6O0.box),((2,563,1,0),P2L563S1O0.box),((2,563,2,0),P2L563S2O0.box),((2,563,3,0),P2L563S3O0.box),((2,563,4,0),P2L563S4O0.box),((2,563,5,0),P2L563S5O0.box),((2,563,6,0),P2L563S6O0.box),((2,563,7,0),P2L563S7O0.box),((2,650,0,0),P2L650S0O0.box),((2,650,3,0),P2L650S3O0.box),((2,650,4,0),P2L650S4O0.box),((2,650,5,0),P2L650S5O0.box),((2,658,1,0),P2L658S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP2L553S3O0 : source (2,553,3,0) = some P2L553S3O0.box := by decide +kernel
theorem sourceP2L553S4O0 : source (2,553,4,0) = some P2L553S4O0.box := by decide +kernel
theorem sourceP2L553S5O0 : source (2,553,5,0) = some P2L553S5O0.box := by decide +kernel
theorem sourceP2L553S6O0 : source (2,553,6,0) = some P2L553S6O0.box := by decide +kernel
theorem sourceP2L563S1O0 : source (2,563,1,0) = some P2L563S1O0.box := by decide +kernel
theorem sourceP2L563S2O0 : source (2,563,2,0) = some P2L563S2O0.box := by decide +kernel
theorem sourceP2L563S3O0 : source (2,563,3,0) = some P2L563S3O0.box := by decide +kernel
theorem sourceP2L563S4O0 : source (2,563,4,0) = some P2L563S4O0.box := by decide +kernel
theorem sourceP2L563S5O0 : source (2,563,5,0) = some P2L563S5O0.box := by decide +kernel
theorem sourceP2L563S6O0 : source (2,563,6,0) = some P2L563S6O0.box := by decide +kernel
theorem sourceP2L563S7O0 : source (2,563,7,0) = some P2L563S7O0.box := by decide +kernel
theorem sourceP2L650S0O0 : source (2,650,0,0) = some P2L650S0O0.box := by decide +kernel
theorem sourceP2L650S3O0 : source (2,650,3,0) = some P2L650S3O0.box := by decide +kernel
theorem sourceP2L650S4O0 : source (2,650,4,0) = some P2L650S4O0.box := by decide +kernel
theorem sourceP2L650S5O0 : source (2,650,5,0) = some P2L650S5O0.box := by decide +kernel
theorem sourceP2L658S1O0 : source (2,658,1,0) = some P2L658S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (2,553,3,0) ∨ k = (2,553,4,0) ∨ k = (2,553,5,0) ∨ k = (2,553,6,0) ∨ k = (2,563,1,0) ∨ k = (2,563,2,0) ∨ k = (2,563,3,0) ∨ k = (2,563,4,0) ∨ k = (2,563,5,0) ∨ k = (2,563,6,0) ∨ k = (2,563,7,0) ∨ k = (2,650,0,0) ∨ k = (2,650,3,0) ∨ k = (2,650,4,0) ∨ k = (2,650,5,0) ∨ k = (2,658,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0002.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P2L553S3O0.box = b := Option.some.inj (sourceP2L553S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0002.rowP2L553S3O0 p w inside
  · subst k
    have same : P2L553S4O0.box = b := Option.some.inj (sourceP2L553S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0002.rowP2L553S4O0 p w inside
  · subst k
    have same : P2L553S5O0.box = b := Option.some.inj (sourceP2L553S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0002.rowP2L553S5O0 p w inside
  · subst k
    have same : P2L553S6O0.box = b := Option.some.inj (sourceP2L553S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0002.rowP2L553S6O0 p w inside
  · subst k
    have same : P2L563S1O0.box = b := Option.some.inj (sourceP2L563S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0002.rowP2L563S1O0 p w inside
  · subst k
    have same : P2L563S2O0.box = b := Option.some.inj (sourceP2L563S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0002.rowP2L563S2O0 p w inside
  · subst k
    have same : P2L563S3O0.box = b := Option.some.inj (sourceP2L563S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0002.rowP2L563S3O0 p w inside
  · subst k
    have same : P2L563S4O0.box = b := Option.some.inj (sourceP2L563S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0002.rowP2L563S4O0 p w inside
  · subst k
    have same : P2L563S5O0.box = b := Option.some.inj (sourceP2L563S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0002.rowP2L563S5O0 p w inside
  · subst k
    have same : P2L563S6O0.box = b := Option.some.inj (sourceP2L563S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0002.rowP2L563S6O0 p w inside
  · subst k
    have same : P2L563S7O0.box = b := Option.some.inj (sourceP2L563S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0002.rowP2L563S7O0 p w inside
  · subst k
    have same : P2L650S0O0.box = b := Option.some.inj (sourceP2L650S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0002.rowP2L650S0O0 p w inside
  · subst k
    have same : P2L650S3O0.box = b := Option.some.inj (sourceP2L650S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0002.rowP2L650S3O0 p w inside
  · subst k
    have same : P2L650S4O0.box = b := Option.some.inj (sourceP2L650S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0002.rowP2L650S4O0 p w inside
  · subst k
    have same : P2L650S5O0.box = b := Option.some.inj (sourceP2L650S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0002.rowP2L650S5O0 p w inside
  · subst k
    have same : P2L658S1O0.box = b := Option.some.inj (sourceP2L658S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0002.rowP2L658S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0002Block0002
