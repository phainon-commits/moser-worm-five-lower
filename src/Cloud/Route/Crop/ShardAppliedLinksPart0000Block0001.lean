import Cloud.Route.Crop.AppliedLinksPart0000Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,246,7,0),P0L246S7O0.box),((0,823,0,0),P0L823S0O0.box),((0,823,1,0),P0L823S1O0.box),((0,823,3,0),P0L823S3O0.box),((0,991,0,0),P0L991S0O0.box),((0,991,1,0),P0L991S1O0.box),((0,1203,0,0),P0L1203S0O0.box),((0,1203,1,0),P0L1203S1O0.box),((0,1203,2,0),P0L1203S2O0.box),((0,1443,0,0),P0L1443S0O0.box),((0,1443,1,0),P0L1443S1O0.box),((0,1443,2,0),P0L1443S2O0.box),((0,1443,3,0),P0L1443S3O0.box),((0,1443,4,0),P0L1443S4O0.box),((0,1443,5,0),P0L1443S5O0.box),((0,1498,0,0),P0L1498S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L246S7O0 : source (0,246,7,0) = some P0L246S7O0.box := by decide +kernel
theorem sourceP0L823S0O0 : source (0,823,0,0) = some P0L823S0O0.box := by decide +kernel
theorem sourceP0L823S1O0 : source (0,823,1,0) = some P0L823S1O0.box := by decide +kernel
theorem sourceP0L823S3O0 : source (0,823,3,0) = some P0L823S3O0.box := by decide +kernel
theorem sourceP0L991S0O0 : source (0,991,0,0) = some P0L991S0O0.box := by decide +kernel
theorem sourceP0L991S1O0 : source (0,991,1,0) = some P0L991S1O0.box := by decide +kernel
theorem sourceP0L1203S0O0 : source (0,1203,0,0) = some P0L1203S0O0.box := by decide +kernel
theorem sourceP0L1203S1O0 : source (0,1203,1,0) = some P0L1203S1O0.box := by decide +kernel
theorem sourceP0L1203S2O0 : source (0,1203,2,0) = some P0L1203S2O0.box := by decide +kernel
theorem sourceP0L1443S0O0 : source (0,1443,0,0) = some P0L1443S0O0.box := by decide +kernel
theorem sourceP0L1443S1O0 : source (0,1443,1,0) = some P0L1443S1O0.box := by decide +kernel
theorem sourceP0L1443S2O0 : source (0,1443,2,0) = some P0L1443S2O0.box := by decide +kernel
theorem sourceP0L1443S3O0 : source (0,1443,3,0) = some P0L1443S3O0.box := by decide +kernel
theorem sourceP0L1443S4O0 : source (0,1443,4,0) = some P0L1443S4O0.box := by decide +kernel
theorem sourceP0L1443S5O0 : source (0,1443,5,0) = some P0L1443S5O0.box := by decide +kernel
theorem sourceP0L1498S0O0 : source (0,1498,0,0) = some P0L1498S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,246,7,0) ∨ k = (0,823,0,0) ∨ k = (0,823,1,0) ∨ k = (0,823,3,0) ∨ k = (0,991,0,0) ∨ k = (0,991,1,0) ∨ k = (0,1203,0,0) ∨ k = (0,1203,1,0) ∨ k = (0,1203,2,0) ∨ k = (0,1443,0,0) ∨ k = (0,1443,1,0) ∨ k = (0,1443,2,0) ∨ k = (0,1443,3,0) ∨ k = (0,1443,4,0) ∨ k = (0,1443,5,0) ∨ k = (0,1498,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L246S7O0.box = b := Option.some.inj (sourceP0L246S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0001.rowP0L246S7O0 p w inside
  · subst k
    have same : P0L823S0O0.box = b := Option.some.inj (sourceP0L823S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0001.rowP0L823S0O0 p w inside
  · subst k
    have same : P0L823S1O0.box = b := Option.some.inj (sourceP0L823S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0001.rowP0L823S1O0 p w inside
  · subst k
    have same : P0L823S3O0.box = b := Option.some.inj (sourceP0L823S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0001.rowP0L823S3O0 p w inside
  · subst k
    have same : P0L991S0O0.box = b := Option.some.inj (sourceP0L991S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0001.rowP0L991S0O0 p w inside
  · subst k
    have same : P0L991S1O0.box = b := Option.some.inj (sourceP0L991S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0001.rowP0L991S1O0 p w inside
  · subst k
    have same : P0L1203S0O0.box = b := Option.some.inj (sourceP0L1203S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0001.rowP0L1203S0O0 p w inside
  · subst k
    have same : P0L1203S1O0.box = b := Option.some.inj (sourceP0L1203S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0001.rowP0L1203S1O0 p w inside
  · subst k
    have same : P0L1203S2O0.box = b := Option.some.inj (sourceP0L1203S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0001.rowP0L1203S2O0 p w inside
  · subst k
    have same : P0L1443S0O0.box = b := Option.some.inj (sourceP0L1443S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0001.rowP0L1443S0O0 p w inside
  · subst k
    have same : P0L1443S1O0.box = b := Option.some.inj (sourceP0L1443S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0001.rowP0L1443S1O0 p w inside
  · subst k
    have same : P0L1443S2O0.box = b := Option.some.inj (sourceP0L1443S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0001.rowP0L1443S2O0 p w inside
  · subst k
    have same : P0L1443S3O0.box = b := Option.some.inj (sourceP0L1443S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0001.rowP0L1443S3O0 p w inside
  · subst k
    have same : P0L1443S4O0.box = b := Option.some.inj (sourceP0L1443S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0001.rowP0L1443S4O0 p w inside
  · subst k
    have same : P0L1443S5O0.box = b := Option.some.inj (sourceP0L1443S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0001.rowP0L1443S5O0 p w inside
  · subst k
    have same : P0L1498S0O0.box = b := Option.some.inj (sourceP0L1498S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0001.rowP0L1498S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0001
