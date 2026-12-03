import Cloud.Route.Crop.AppliedLinksPart0525Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0525Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((525,1410,7,0),P525L1410S7O0.box),((525,1410,8,0),P525L1410S8O0.box),((525,1410,9,0),P525L1410S9O0.box),((525,1410,10,0),P525L1410S10O0.box),((525,1410,15,0),P525L1410S15O0.box),((525,1410,16,0),P525L1410S16O0.box),((525,1410,17,0),P525L1410S17O0.box),((525,1420,0,0),P525L1420S0O0.box),((525,1420,1,0),P525L1420S1O0.box),((525,1420,2,0),P525L1420S2O0.box),((525,1420,3,0),P525L1420S3O0.box),((525,1420,5,0),P525L1420S5O0.box),((525,1420,7,0),P525L1420S7O0.box),((525,1420,13,0),P525L1420S13O0.box),((525,1420,15,0),P525L1420S15O0.box),((525,1615,0,0),P525L1615S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP525L1410S7O0 : source (525,1410,7,0) = some P525L1410S7O0.box := by decide +kernel
theorem sourceP525L1410S8O0 : source (525,1410,8,0) = some P525L1410S8O0.box := by decide +kernel
theorem sourceP525L1410S9O0 : source (525,1410,9,0) = some P525L1410S9O0.box := by decide +kernel
theorem sourceP525L1410S10O0 : source (525,1410,10,0) = some P525L1410S10O0.box := by decide +kernel
theorem sourceP525L1410S15O0 : source (525,1410,15,0) = some P525L1410S15O0.box := by decide +kernel
theorem sourceP525L1410S16O0 : source (525,1410,16,0) = some P525L1410S16O0.box := by decide +kernel
theorem sourceP525L1410S17O0 : source (525,1410,17,0) = some P525L1410S17O0.box := by decide +kernel
theorem sourceP525L1420S0O0 : source (525,1420,0,0) = some P525L1420S0O0.box := by decide +kernel
theorem sourceP525L1420S1O0 : source (525,1420,1,0) = some P525L1420S1O0.box := by decide +kernel
theorem sourceP525L1420S2O0 : source (525,1420,2,0) = some P525L1420S2O0.box := by decide +kernel
theorem sourceP525L1420S3O0 : source (525,1420,3,0) = some P525L1420S3O0.box := by decide +kernel
theorem sourceP525L1420S5O0 : source (525,1420,5,0) = some P525L1420S5O0.box := by decide +kernel
theorem sourceP525L1420S7O0 : source (525,1420,7,0) = some P525L1420S7O0.box := by decide +kernel
theorem sourceP525L1420S13O0 : source (525,1420,13,0) = some P525L1420S13O0.box := by decide +kernel
theorem sourceP525L1420S15O0 : source (525,1420,15,0) = some P525L1420S15O0.box := by decide +kernel
theorem sourceP525L1615S0O0 : source (525,1615,0,0) = some P525L1615S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (525,1410,7,0) ∨ k = (525,1410,8,0) ∨ k = (525,1410,9,0) ∨ k = (525,1410,10,0) ∨ k = (525,1410,15,0) ∨ k = (525,1410,16,0) ∨ k = (525,1410,17,0) ∨ k = (525,1420,0,0) ∨ k = (525,1420,1,0) ∨ k = (525,1420,2,0) ∨ k = (525,1420,3,0) ∨ k = (525,1420,5,0) ∨ k = (525,1420,7,0) ∨ k = (525,1420,13,0) ∨ k = (525,1420,15,0) ∨ k = (525,1615,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0525.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P525L1410S7O0.box = b := Option.some.inj (sourceP525L1410S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0003.rowP525L1410S7O0 p w inside
  · subst k
    have same : P525L1410S8O0.box = b := Option.some.inj (sourceP525L1410S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0003.rowP525L1410S8O0 p w inside
  · subst k
    have same : P525L1410S9O0.box = b := Option.some.inj (sourceP525L1410S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0003.rowP525L1410S9O0 p w inside
  · subst k
    have same : P525L1410S10O0.box = b := Option.some.inj (sourceP525L1410S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0003.rowP525L1410S10O0 p w inside
  · subst k
    have same : P525L1410S15O0.box = b := Option.some.inj (sourceP525L1410S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0003.rowP525L1410S15O0 p w inside
  · subst k
    have same : P525L1410S16O0.box = b := Option.some.inj (sourceP525L1410S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0003.rowP525L1410S16O0 p w inside
  · subst k
    have same : P525L1410S17O0.box = b := Option.some.inj (sourceP525L1410S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0003.rowP525L1410S17O0 p w inside
  · subst k
    have same : P525L1420S0O0.box = b := Option.some.inj (sourceP525L1420S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0003.rowP525L1420S0O0 p w inside
  · subst k
    have same : P525L1420S1O0.box = b := Option.some.inj (sourceP525L1420S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0003.rowP525L1420S1O0 p w inside
  · subst k
    have same : P525L1420S2O0.box = b := Option.some.inj (sourceP525L1420S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0003.rowP525L1420S2O0 p w inside
  · subst k
    have same : P525L1420S3O0.box = b := Option.some.inj (sourceP525L1420S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0003.rowP525L1420S3O0 p w inside
  · subst k
    have same : P525L1420S5O0.box = b := Option.some.inj (sourceP525L1420S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0003.rowP525L1420S5O0 p w inside
  · subst k
    have same : P525L1420S7O0.box = b := Option.some.inj (sourceP525L1420S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0003.rowP525L1420S7O0 p w inside
  · subst k
    have same : P525L1420S13O0.box = b := Option.some.inj (sourceP525L1420S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0003.rowP525L1420S13O0 p w inside
  · subst k
    have same : P525L1420S15O0.box = b := Option.some.inj (sourceP525L1420S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0003.rowP525L1420S15O0 p w inside
  · subst k
    have same : P525L1615S0O0.box = b := Option.some.inj (sourceP525L1615S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0003.rowP525L1615S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0525Block0003
