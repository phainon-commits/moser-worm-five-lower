import Cloud.Route.Crop.AppliedLinksPart0015Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0015Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((15,761,36,0),P15L761S36O0.box),((15,1072,1,0),P15L1072S1O0.box),((15,1072,3,0),P15L1072S3O0.box),((15,1072,5,0),P15L1072S5O0.box),((15,1072,6,0),P15L1072S6O0.box),((15,1072,7,0),P15L1072S7O0.box),((15,1072,8,0),P15L1072S8O0.box),((15,1072,10,0),P15L1072S10O0.box),((15,1072,11,0),P15L1072S11O0.box),((15,1072,12,0),P15L1072S12O0.box),((15,1072,13,0),P15L1072S13O0.box),((15,1072,15,0),P15L1072S15O0.box),((15,1072,16,0),P15L1072S16O0.box),((15,1072,17,0),P15L1072S17O0.box),((15,1072,18,0),P15L1072S18O0.box),((15,1072,19,0),P15L1072S19O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP15L761S36O0 : source (15,761,36,0) = some P15L761S36O0.box := by decide +kernel
theorem sourceP15L1072S1O0 : source (15,1072,1,0) = some P15L1072S1O0.box := by decide +kernel
theorem sourceP15L1072S3O0 : source (15,1072,3,0) = some P15L1072S3O0.box := by decide +kernel
theorem sourceP15L1072S5O0 : source (15,1072,5,0) = some P15L1072S5O0.box := by decide +kernel
theorem sourceP15L1072S6O0 : source (15,1072,6,0) = some P15L1072S6O0.box := by decide +kernel
theorem sourceP15L1072S7O0 : source (15,1072,7,0) = some P15L1072S7O0.box := by decide +kernel
theorem sourceP15L1072S8O0 : source (15,1072,8,0) = some P15L1072S8O0.box := by decide +kernel
theorem sourceP15L1072S10O0 : source (15,1072,10,0) = some P15L1072S10O0.box := by decide +kernel
theorem sourceP15L1072S11O0 : source (15,1072,11,0) = some P15L1072S11O0.box := by decide +kernel
theorem sourceP15L1072S12O0 : source (15,1072,12,0) = some P15L1072S12O0.box := by decide +kernel
theorem sourceP15L1072S13O0 : source (15,1072,13,0) = some P15L1072S13O0.box := by decide +kernel
theorem sourceP15L1072S15O0 : source (15,1072,15,0) = some P15L1072S15O0.box := by decide +kernel
theorem sourceP15L1072S16O0 : source (15,1072,16,0) = some P15L1072S16O0.box := by decide +kernel
theorem sourceP15L1072S17O0 : source (15,1072,17,0) = some P15L1072S17O0.box := by decide +kernel
theorem sourceP15L1072S18O0 : source (15,1072,18,0) = some P15L1072S18O0.box := by decide +kernel
theorem sourceP15L1072S19O0 : source (15,1072,19,0) = some P15L1072S19O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (15,761,36,0) ∨ k = (15,1072,1,0) ∨ k = (15,1072,3,0) ∨ k = (15,1072,5,0) ∨ k = (15,1072,6,0) ∨ k = (15,1072,7,0) ∨ k = (15,1072,8,0) ∨ k = (15,1072,10,0) ∨ k = (15,1072,11,0) ∨ k = (15,1072,12,0) ∨ k = (15,1072,13,0) ∨ k = (15,1072,15,0) ∨ k = (15,1072,16,0) ∨ k = (15,1072,17,0) ∨ k = (15,1072,18,0) ∨ k = (15,1072,19,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0015.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P15L761S36O0.box = b := Option.some.inj (sourceP15L761S36O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0002.rowP15L761S36O0 p w inside
  · subst k
    have same : P15L1072S1O0.box = b := Option.some.inj (sourceP15L1072S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0002.rowP15L1072S1O0 p w inside
  · subst k
    have same : P15L1072S3O0.box = b := Option.some.inj (sourceP15L1072S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0002.rowP15L1072S3O0 p w inside
  · subst k
    have same : P15L1072S5O0.box = b := Option.some.inj (sourceP15L1072S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0002.rowP15L1072S5O0 p w inside
  · subst k
    have same : P15L1072S6O0.box = b := Option.some.inj (sourceP15L1072S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0002.rowP15L1072S6O0 p w inside
  · subst k
    have same : P15L1072S7O0.box = b := Option.some.inj (sourceP15L1072S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0002.rowP15L1072S7O0 p w inside
  · subst k
    have same : P15L1072S8O0.box = b := Option.some.inj (sourceP15L1072S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0002.rowP15L1072S8O0 p w inside
  · subst k
    have same : P15L1072S10O0.box = b := Option.some.inj (sourceP15L1072S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0002.rowP15L1072S10O0 p w inside
  · subst k
    have same : P15L1072S11O0.box = b := Option.some.inj (sourceP15L1072S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0002.rowP15L1072S11O0 p w inside
  · subst k
    have same : P15L1072S12O0.box = b := Option.some.inj (sourceP15L1072S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0002.rowP15L1072S12O0 p w inside
  · subst k
    have same : P15L1072S13O0.box = b := Option.some.inj (sourceP15L1072S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0002.rowP15L1072S13O0 p w inside
  · subst k
    have same : P15L1072S15O0.box = b := Option.some.inj (sourceP15L1072S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0002.rowP15L1072S15O0 p w inside
  · subst k
    have same : P15L1072S16O0.box = b := Option.some.inj (sourceP15L1072S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0002.rowP15L1072S16O0 p w inside
  · subst k
    have same : P15L1072S17O0.box = b := Option.some.inj (sourceP15L1072S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0002.rowP15L1072S17O0 p w inside
  · subst k
    have same : P15L1072S18O0.box = b := Option.some.inj (sourceP15L1072S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0002.rowP15L1072S18O0 p w inside
  · subst k
    have same : P15L1072S19O0.box = b := Option.some.inj (sourceP15L1072S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0002.rowP15L1072S19O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0015Block0002
