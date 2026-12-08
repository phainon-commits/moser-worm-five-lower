import Cloud.Route.Crop.AppliedLinksPart0002Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0002Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((2,377,2,0),P2L377S2O0.box),((2,379,0,0),P2L379S0O0.box),((2,379,1,0),P2L379S1O0.box),((2,379,2,0),P2L379S2O0.box),((2,380,0,0),P2L380S0O0.box),((2,380,1,0),P2L380S1O0.box),((2,537,0,0),P2L537S0O0.box),((2,537,1,0),P2L537S1O0.box),((2,540,0,0),P2L540S0O0.box),((2,540,1,0),P2L540S1O0.box),((2,548,0,0),P2L548S0O0.box),((2,548,2,0),P2L548S2O0.box),((2,548,3,0),P2L548S3O0.box),((2,553,0,0),P2L553S0O0.box),((2,553,1,0),P2L553S1O0.box),((2,553,2,0),P2L553S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP2L377S2O0 : source (2,377,2,0) = some P2L377S2O0.box := by decide +kernel
theorem sourceP2L379S0O0 : source (2,379,0,0) = some P2L379S0O0.box := by decide +kernel
theorem sourceP2L379S1O0 : source (2,379,1,0) = some P2L379S1O0.box := by decide +kernel
theorem sourceP2L379S2O0 : source (2,379,2,0) = some P2L379S2O0.box := by decide +kernel
theorem sourceP2L380S0O0 : source (2,380,0,0) = some P2L380S0O0.box := by decide +kernel
theorem sourceP2L380S1O0 : source (2,380,1,0) = some P2L380S1O0.box := by decide +kernel
theorem sourceP2L537S0O0 : source (2,537,0,0) = some P2L537S0O0.box := by decide +kernel
theorem sourceP2L537S1O0 : source (2,537,1,0) = some P2L537S1O0.box := by decide +kernel
theorem sourceP2L540S0O0 : source (2,540,0,0) = some P2L540S0O0.box := by decide +kernel
theorem sourceP2L540S1O0 : source (2,540,1,0) = some P2L540S1O0.box := by decide +kernel
theorem sourceP2L548S0O0 : source (2,548,0,0) = some P2L548S0O0.box := by decide +kernel
theorem sourceP2L548S2O0 : source (2,548,2,0) = some P2L548S2O0.box := by decide +kernel
theorem sourceP2L548S3O0 : source (2,548,3,0) = some P2L548S3O0.box := by decide +kernel
theorem sourceP2L553S0O0 : source (2,553,0,0) = some P2L553S0O0.box := by decide +kernel
theorem sourceP2L553S1O0 : source (2,553,1,0) = some P2L553S1O0.box := by decide +kernel
theorem sourceP2L553S2O0 : source (2,553,2,0) = some P2L553S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (2,377,2,0) ∨ k = (2,379,0,0) ∨ k = (2,379,1,0) ∨ k = (2,379,2,0) ∨ k = (2,380,0,0) ∨ k = (2,380,1,0) ∨ k = (2,537,0,0) ∨ k = (2,537,1,0) ∨ k = (2,540,0,0) ∨ k = (2,540,1,0) ∨ k = (2,548,0,0) ∨ k = (2,548,2,0) ∨ k = (2,548,3,0) ∨ k = (2,553,0,0) ∨ k = (2,553,1,0) ∨ k = (2,553,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0002.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P2L377S2O0.box = b := Option.some.inj (sourceP2L377S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0001.rowP2L377S2O0 p w inside
  · subst k
    have same : P2L379S0O0.box = b := Option.some.inj (sourceP2L379S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0001.rowP2L379S0O0 p w inside
  · subst k
    have same : P2L379S1O0.box = b := Option.some.inj (sourceP2L379S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0001.rowP2L379S1O0 p w inside
  · subst k
    have same : P2L379S2O0.box = b := Option.some.inj (sourceP2L379S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0001.rowP2L379S2O0 p w inside
  · subst k
    have same : P2L380S0O0.box = b := Option.some.inj (sourceP2L380S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0001.rowP2L380S0O0 p w inside
  · subst k
    have same : P2L380S1O0.box = b := Option.some.inj (sourceP2L380S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0001.rowP2L380S1O0 p w inside
  · subst k
    have same : P2L537S0O0.box = b := Option.some.inj (sourceP2L537S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0001.rowP2L537S0O0 p w inside
  · subst k
    have same : P2L537S1O0.box = b := Option.some.inj (sourceP2L537S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0001.rowP2L537S1O0 p w inside
  · subst k
    have same : P2L540S0O0.box = b := Option.some.inj (sourceP2L540S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0001.rowP2L540S0O0 p w inside
  · subst k
    have same : P2L540S1O0.box = b := Option.some.inj (sourceP2L540S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0001.rowP2L540S1O0 p w inside
  · subst k
    have same : P2L548S0O0.box = b := Option.some.inj (sourceP2L548S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0001.rowP2L548S0O0 p w inside
  · subst k
    have same : P2L548S2O0.box = b := Option.some.inj (sourceP2L548S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0001.rowP2L548S2O0 p w inside
  · subst k
    have same : P2L548S3O0.box = b := Option.some.inj (sourceP2L548S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0001.rowP2L548S3O0 p w inside
  · subst k
    have same : P2L553S0O0.box = b := Option.some.inj (sourceP2L553S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0001.rowP2L553S0O0 p w inside
  · subst k
    have same : P2L553S1O0.box = b := Option.some.inj (sourceP2L553S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0001.rowP2L553S1O0 p w inside
  · subst k
    have same : P2L553S2O0.box = b := Option.some.inj (sourceP2L553S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0001.rowP2L553S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0002Block0001
