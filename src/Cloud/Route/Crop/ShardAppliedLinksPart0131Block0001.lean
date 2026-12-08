import Cloud.Route.Crop.AppliedLinksPart0131Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0131Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((131,780,5,0),P131L780S5O0.box),((131,783,0,0),P131L783S0O0.box),((131,783,1,0),P131L783S1O0.box),((131,784,0,0),P131L784S0O0.box),((131,784,1,0),P131L784S1O0.box),((131,784,2,0),P131L784S2O0.box),((131,823,1,0),P131L823S1O0.box),((131,835,0,0),P131L835S0O0.box),((131,835,1,0),P131L835S1O0.box),((131,835,2,0),P131L835S2O0.box),((131,835,3,0),P131L835S3O0.box),((131,835,4,0),P131L835S4O0.box),((131,996,0,0),P131L996S0O0.box),((131,1004,0,0),P131L1004S0O0.box),((131,1004,1,0),P131L1004S1O0.box),((131,1004,2,0),P131L1004S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP131L780S5O0 : source (131,780,5,0) = some P131L780S5O0.box := by decide +kernel
theorem sourceP131L783S0O0 : source (131,783,0,0) = some P131L783S0O0.box := by decide +kernel
theorem sourceP131L783S1O0 : source (131,783,1,0) = some P131L783S1O0.box := by decide +kernel
theorem sourceP131L784S0O0 : source (131,784,0,0) = some P131L784S0O0.box := by decide +kernel
theorem sourceP131L784S1O0 : source (131,784,1,0) = some P131L784S1O0.box := by decide +kernel
theorem sourceP131L784S2O0 : source (131,784,2,0) = some P131L784S2O0.box := by decide +kernel
theorem sourceP131L823S1O0 : source (131,823,1,0) = some P131L823S1O0.box := by decide +kernel
theorem sourceP131L835S0O0 : source (131,835,0,0) = some P131L835S0O0.box := by decide +kernel
theorem sourceP131L835S1O0 : source (131,835,1,0) = some P131L835S1O0.box := by decide +kernel
theorem sourceP131L835S2O0 : source (131,835,2,0) = some P131L835S2O0.box := by decide +kernel
theorem sourceP131L835S3O0 : source (131,835,3,0) = some P131L835S3O0.box := by decide +kernel
theorem sourceP131L835S4O0 : source (131,835,4,0) = some P131L835S4O0.box := by decide +kernel
theorem sourceP131L996S0O0 : source (131,996,0,0) = some P131L996S0O0.box := by decide +kernel
theorem sourceP131L1004S0O0 : source (131,1004,0,0) = some P131L1004S0O0.box := by decide +kernel
theorem sourceP131L1004S1O0 : source (131,1004,1,0) = some P131L1004S1O0.box := by decide +kernel
theorem sourceP131L1004S2O0 : source (131,1004,2,0) = some P131L1004S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (131,780,5,0) ∨ k = (131,783,0,0) ∨ k = (131,783,1,0) ∨ k = (131,784,0,0) ∨ k = (131,784,1,0) ∨ k = (131,784,2,0) ∨ k = (131,823,1,0) ∨ k = (131,835,0,0) ∨ k = (131,835,1,0) ∨ k = (131,835,2,0) ∨ k = (131,835,3,0) ∨ k = (131,835,4,0) ∨ k = (131,996,0,0) ∨ k = (131,1004,0,0) ∨ k = (131,1004,1,0) ∨ k = (131,1004,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0131.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P131L780S5O0.box = b := Option.some.inj (sourceP131L780S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0001.rowP131L780S5O0 p w inside
  · subst k
    have same : P131L783S0O0.box = b := Option.some.inj (sourceP131L783S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0001.rowP131L783S0O0 p w inside
  · subst k
    have same : P131L783S1O0.box = b := Option.some.inj (sourceP131L783S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0001.rowP131L783S1O0 p w inside
  · subst k
    have same : P131L784S0O0.box = b := Option.some.inj (sourceP131L784S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0001.rowP131L784S0O0 p w inside
  · subst k
    have same : P131L784S1O0.box = b := Option.some.inj (sourceP131L784S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0001.rowP131L784S1O0 p w inside
  · subst k
    have same : P131L784S2O0.box = b := Option.some.inj (sourceP131L784S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0001.rowP131L784S2O0 p w inside
  · subst k
    have same : P131L823S1O0.box = b := Option.some.inj (sourceP131L823S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0001.rowP131L823S1O0 p w inside
  · subst k
    have same : P131L835S0O0.box = b := Option.some.inj (sourceP131L835S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0001.rowP131L835S0O0 p w inside
  · subst k
    have same : P131L835S1O0.box = b := Option.some.inj (sourceP131L835S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0001.rowP131L835S1O0 p w inside
  · subst k
    have same : P131L835S2O0.box = b := Option.some.inj (sourceP131L835S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0001.rowP131L835S2O0 p w inside
  · subst k
    have same : P131L835S3O0.box = b := Option.some.inj (sourceP131L835S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0001.rowP131L835S3O0 p w inside
  · subst k
    have same : P131L835S4O0.box = b := Option.some.inj (sourceP131L835S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0001.rowP131L835S4O0 p w inside
  · subst k
    have same : P131L996S0O0.box = b := Option.some.inj (sourceP131L996S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0001.rowP131L996S0O0 p w inside
  · subst k
    have same : P131L1004S0O0.box = b := Option.some.inj (sourceP131L1004S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0001.rowP131L1004S0O0 p w inside
  · subst k
    have same : P131L1004S1O0.box = b := Option.some.inj (sourceP131L1004S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0001.rowP131L1004S1O0 p w inside
  · subst k
    have same : P131L1004S2O0.box = b := Option.some.inj (sourceP131L1004S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0001.rowP131L1004S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0131Block0001
