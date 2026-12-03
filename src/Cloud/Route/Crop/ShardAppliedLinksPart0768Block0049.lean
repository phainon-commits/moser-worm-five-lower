import Cloud.Route.Crop.AppliedLinksPart0768Block0049
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0049
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,23376,7,0),P768L23376S7O0.box),((768,23380,3,0),P768L23380S3O0.box),((768,23380,4,0),P768L23380S4O0.box),((768,23380,9,0),P768L23380S9O0.box),((768,23380,10,0),P768L23380S10O0.box),((768,23386,1,0),P768L23386S1O0.box),((768,23386,2,0),P768L23386S2O0.box),((768,23397,3,0),P768L23397S3O0.box),((768,23410,0,0),P768L23410S0O0.box),((768,23410,1,0),P768L23410S1O0.box),((768,23410,5,0),P768L23410S5O0.box),((768,23410,15,0),P768L23410S15O0.box),((768,23410,16,0),P768L23410S16O0.box),((768,23421,0,0),P768L23421S0O0.box),((768,23421,1,0),P768L23421S1O0.box),((768,23421,2,0),P768L23421S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L23376S7O0 : source (768,23376,7,0) = some P768L23376S7O0.box := by decide +kernel
theorem sourceP768L23380S3O0 : source (768,23380,3,0) = some P768L23380S3O0.box := by decide +kernel
theorem sourceP768L23380S4O0 : source (768,23380,4,0) = some P768L23380S4O0.box := by decide +kernel
theorem sourceP768L23380S9O0 : source (768,23380,9,0) = some P768L23380S9O0.box := by decide +kernel
theorem sourceP768L23380S10O0 : source (768,23380,10,0) = some P768L23380S10O0.box := by decide +kernel
theorem sourceP768L23386S1O0 : source (768,23386,1,0) = some P768L23386S1O0.box := by decide +kernel
theorem sourceP768L23386S2O0 : source (768,23386,2,0) = some P768L23386S2O0.box := by decide +kernel
theorem sourceP768L23397S3O0 : source (768,23397,3,0) = some P768L23397S3O0.box := by decide +kernel
theorem sourceP768L23410S0O0 : source (768,23410,0,0) = some P768L23410S0O0.box := by decide +kernel
theorem sourceP768L23410S1O0 : source (768,23410,1,0) = some P768L23410S1O0.box := by decide +kernel
theorem sourceP768L23410S5O0 : source (768,23410,5,0) = some P768L23410S5O0.box := by decide +kernel
theorem sourceP768L23410S15O0 : source (768,23410,15,0) = some P768L23410S15O0.box := by decide +kernel
theorem sourceP768L23410S16O0 : source (768,23410,16,0) = some P768L23410S16O0.box := by decide +kernel
theorem sourceP768L23421S0O0 : source (768,23421,0,0) = some P768L23421S0O0.box := by decide +kernel
theorem sourceP768L23421S1O0 : source (768,23421,1,0) = some P768L23421S1O0.box := by decide +kernel
theorem sourceP768L23421S2O0 : source (768,23421,2,0) = some P768L23421S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,23376,7,0) ∨ k = (768,23380,3,0) ∨ k = (768,23380,4,0) ∨ k = (768,23380,9,0) ∨ k = (768,23380,10,0) ∨ k = (768,23386,1,0) ∨ k = (768,23386,2,0) ∨ k = (768,23397,3,0) ∨ k = (768,23410,0,0) ∨ k = (768,23410,1,0) ∨ k = (768,23410,5,0) ∨ k = (768,23410,15,0) ∨ k = (768,23410,16,0) ∨ k = (768,23421,0,0) ∨ k = (768,23421,1,0) ∨ k = (768,23421,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L23376S7O0.box = b := Option.some.inj (sourceP768L23376S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0049.rowP768L23376S7O0 p w inside
  · subst k
    have same : P768L23380S3O0.box = b := Option.some.inj (sourceP768L23380S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0049.rowP768L23380S3O0 p w inside
  · subst k
    have same : P768L23380S4O0.box = b := Option.some.inj (sourceP768L23380S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0049.rowP768L23380S4O0 p w inside
  · subst k
    have same : P768L23380S9O0.box = b := Option.some.inj (sourceP768L23380S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0049.rowP768L23380S9O0 p w inside
  · subst k
    have same : P768L23380S10O0.box = b := Option.some.inj (sourceP768L23380S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0049.rowP768L23380S10O0 p w inside
  · subst k
    have same : P768L23386S1O0.box = b := Option.some.inj (sourceP768L23386S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0049.rowP768L23386S1O0 p w inside
  · subst k
    have same : P768L23386S2O0.box = b := Option.some.inj (sourceP768L23386S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0049.rowP768L23386S2O0 p w inside
  · subst k
    have same : P768L23397S3O0.box = b := Option.some.inj (sourceP768L23397S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0049.rowP768L23397S3O0 p w inside
  · subst k
    have same : P768L23410S0O0.box = b := Option.some.inj (sourceP768L23410S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0049.rowP768L23410S0O0 p w inside
  · subst k
    have same : P768L23410S1O0.box = b := Option.some.inj (sourceP768L23410S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0049.rowP768L23410S1O0 p w inside
  · subst k
    have same : P768L23410S5O0.box = b := Option.some.inj (sourceP768L23410S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0049.rowP768L23410S5O0 p w inside
  · subst k
    have same : P768L23410S15O0.box = b := Option.some.inj (sourceP768L23410S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0049.rowP768L23410S15O0 p w inside
  · subst k
    have same : P768L23410S16O0.box = b := Option.some.inj (sourceP768L23410S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0049.rowP768L23410S16O0 p w inside
  · subst k
    have same : P768L23421S0O0.box = b := Option.some.inj (sourceP768L23421S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0049.rowP768L23421S0O0 p w inside
  · subst k
    have same : P768L23421S1O0.box = b := Option.some.inj (sourceP768L23421S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0049.rowP768L23421S1O0 p w inside
  · subst k
    have same : P768L23421S2O0.box = b := Option.some.inj (sourceP768L23421S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0049.rowP768L23421S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0049
