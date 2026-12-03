import Cloud.Route.Crop.AppliedLinksPart0784Block0021
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0021
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,12753,10,0),P784L12753S10O0.box),((784,12809,0,0),P784L12809S0O0.box),((784,12809,7,0),P784L12809S7O0.box),((784,12817,2,0),P784L12817S2O0.box),((784,12817,4,0),P784L12817S4O0.box),((784,12817,11,0),P784L12817S11O0.box),((784,12817,12,0),P784L12817S12O0.box),((784,12864,0,0),P784L12864S0O0.box),((784,12864,1,0),P784L12864S1O0.box),((784,12878,1,0),P784L12878S1O0.box),((784,12878,2,0),P784L12878S2O0.box),((784,12878,3,0),P784L12878S3O0.box),((784,12878,4,0),P784L12878S4O0.box),((784,12878,5,0),P784L12878S5O0.box),((784,13112,0,0),P784L13112S0O0.box),((784,13138,1,0),P784L13138S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L12753S10O0 : source (784,12753,10,0) = some P784L12753S10O0.box := by decide +kernel
theorem sourceP784L12809S0O0 : source (784,12809,0,0) = some P784L12809S0O0.box := by decide +kernel
theorem sourceP784L12809S7O0 : source (784,12809,7,0) = some P784L12809S7O0.box := by decide +kernel
theorem sourceP784L12817S2O0 : source (784,12817,2,0) = some P784L12817S2O0.box := by decide +kernel
theorem sourceP784L12817S4O0 : source (784,12817,4,0) = some P784L12817S4O0.box := by decide +kernel
theorem sourceP784L12817S11O0 : source (784,12817,11,0) = some P784L12817S11O0.box := by decide +kernel
theorem sourceP784L12817S12O0 : source (784,12817,12,0) = some P784L12817S12O0.box := by decide +kernel
theorem sourceP784L12864S0O0 : source (784,12864,0,0) = some P784L12864S0O0.box := by decide +kernel
theorem sourceP784L12864S1O0 : source (784,12864,1,0) = some P784L12864S1O0.box := by decide +kernel
theorem sourceP784L12878S1O0 : source (784,12878,1,0) = some P784L12878S1O0.box := by decide +kernel
theorem sourceP784L12878S2O0 : source (784,12878,2,0) = some P784L12878S2O0.box := by decide +kernel
theorem sourceP784L12878S3O0 : source (784,12878,3,0) = some P784L12878S3O0.box := by decide +kernel
theorem sourceP784L12878S4O0 : source (784,12878,4,0) = some P784L12878S4O0.box := by decide +kernel
theorem sourceP784L12878S5O0 : source (784,12878,5,0) = some P784L12878S5O0.box := by decide +kernel
theorem sourceP784L13112S0O0 : source (784,13112,0,0) = some P784L13112S0O0.box := by decide +kernel
theorem sourceP784L13138S1O0 : source (784,13138,1,0) = some P784L13138S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,12753,10,0) ∨ k = (784,12809,0,0) ∨ k = (784,12809,7,0) ∨ k = (784,12817,2,0) ∨ k = (784,12817,4,0) ∨ k = (784,12817,11,0) ∨ k = (784,12817,12,0) ∨ k = (784,12864,0,0) ∨ k = (784,12864,1,0) ∨ k = (784,12878,1,0) ∨ k = (784,12878,2,0) ∨ k = (784,12878,3,0) ∨ k = (784,12878,4,0) ∨ k = (784,12878,5,0) ∨ k = (784,13112,0,0) ∨ k = (784,13138,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P784L12753S10O0.box = b := Option.some.inj (sourceP784L12753S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0021.rowP784L12753S10O0 p w inside
  · subst k
    have same : P784L12809S0O0.box = b := Option.some.inj (sourceP784L12809S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0021.rowP784L12809S0O0 p w inside
  · subst k
    have same : P784L12809S7O0.box = b := Option.some.inj (sourceP784L12809S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0021.rowP784L12809S7O0 p w inside
  · subst k
    have same : P784L12817S2O0.box = b := Option.some.inj (sourceP784L12817S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0021.rowP784L12817S2O0 p w inside
  · subst k
    have same : P784L12817S4O0.box = b := Option.some.inj (sourceP784L12817S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0021.rowP784L12817S4O0 p w inside
  · subst k
    have same : P784L12817S11O0.box = b := Option.some.inj (sourceP784L12817S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0021.rowP784L12817S11O0 p w inside
  · subst k
    have same : P784L12817S12O0.box = b := Option.some.inj (sourceP784L12817S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0021.rowP784L12817S12O0 p w inside
  · subst k
    have same : P784L12864S0O0.box = b := Option.some.inj (sourceP784L12864S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0021.rowP784L12864S0O0 p w inside
  · subst k
    have same : P784L12864S1O0.box = b := Option.some.inj (sourceP784L12864S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0021.rowP784L12864S1O0 p w inside
  · subst k
    have same : P784L12878S1O0.box = b := Option.some.inj (sourceP784L12878S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0021.rowP784L12878S1O0 p w inside
  · subst k
    have same : P784L12878S2O0.box = b := Option.some.inj (sourceP784L12878S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0021.rowP784L12878S2O0 p w inside
  · subst k
    have same : P784L12878S3O0.box = b := Option.some.inj (sourceP784L12878S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0021.rowP784L12878S3O0 p w inside
  · subst k
    have same : P784L12878S4O0.box = b := Option.some.inj (sourceP784L12878S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0021.rowP784L12878S4O0 p w inside
  · subst k
    have same : P784L12878S5O0.box = b := Option.some.inj (sourceP784L12878S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0021.rowP784L12878S5O0 p w inside
  · subst k
    have same : P784L13112S0O0.box = b := Option.some.inj (sourceP784L13112S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0021.rowP784L13112S0O0 p w inside
  · subst k
    have same : P784L13138S1O0.box = b := Option.some.inj (sourceP784L13138S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0021.rowP784L13138S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0021
