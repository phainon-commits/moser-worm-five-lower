import Cloud.Route.Crop.AppliedLinksPart0638Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0638Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((638,1186,5,0),P638L1186S5O0.box),((638,1502,0,0),P638L1502S0O0.box),((638,1691,1,0),P638L1691S1O0.box),((638,1691,2,0),P638L1691S2O0.box),((638,1691,3,0),P638L1691S3O0.box),((638,1691,4,0),P638L1691S4O0.box),((638,1691,5,0),P638L1691S5O0.box),((638,1691,6,0),P638L1691S6O0.box),((638,1691,8,0),P638L1691S8O0.box),((638,1895,0,0),P638L1895S0O0.box),((638,1895,1,0),P638L1895S1O0.box),((638,1895,2,0),P638L1895S2O0.box),((638,1946,0,0),P638L1946S0O0.box),((638,2567,0,0),P638L2567S0O0.box),((638,2873,3,0),P638L2873S3O0.box),((638,2873,4,0),P638L2873S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP638L1186S5O0 : source (638,1186,5,0) = some P638L1186S5O0.box := by decide +kernel
theorem sourceP638L1502S0O0 : source (638,1502,0,0) = some P638L1502S0O0.box := by decide +kernel
theorem sourceP638L1691S1O0 : source (638,1691,1,0) = some P638L1691S1O0.box := by decide +kernel
theorem sourceP638L1691S2O0 : source (638,1691,2,0) = some P638L1691S2O0.box := by decide +kernel
theorem sourceP638L1691S3O0 : source (638,1691,3,0) = some P638L1691S3O0.box := by decide +kernel
theorem sourceP638L1691S4O0 : source (638,1691,4,0) = some P638L1691S4O0.box := by decide +kernel
theorem sourceP638L1691S5O0 : source (638,1691,5,0) = some P638L1691S5O0.box := by decide +kernel
theorem sourceP638L1691S6O0 : source (638,1691,6,0) = some P638L1691S6O0.box := by decide +kernel
theorem sourceP638L1691S8O0 : source (638,1691,8,0) = some P638L1691S8O0.box := by decide +kernel
theorem sourceP638L1895S0O0 : source (638,1895,0,0) = some P638L1895S0O0.box := by decide +kernel
theorem sourceP638L1895S1O0 : source (638,1895,1,0) = some P638L1895S1O0.box := by decide +kernel
theorem sourceP638L1895S2O0 : source (638,1895,2,0) = some P638L1895S2O0.box := by decide +kernel
theorem sourceP638L1946S0O0 : source (638,1946,0,0) = some P638L1946S0O0.box := by decide +kernel
theorem sourceP638L2567S0O0 : source (638,2567,0,0) = some P638L2567S0O0.box := by decide +kernel
theorem sourceP638L2873S3O0 : source (638,2873,3,0) = some P638L2873S3O0.box := by decide +kernel
theorem sourceP638L2873S4O0 : source (638,2873,4,0) = some P638L2873S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (638,1186,5,0) ∨ k = (638,1502,0,0) ∨ k = (638,1691,1,0) ∨ k = (638,1691,2,0) ∨ k = (638,1691,3,0) ∨ k = (638,1691,4,0) ∨ k = (638,1691,5,0) ∨ k = (638,1691,6,0) ∨ k = (638,1691,8,0) ∨ k = (638,1895,0,0) ∨ k = (638,1895,1,0) ∨ k = (638,1895,2,0) ∨ k = (638,1946,0,0) ∨ k = (638,2567,0,0) ∨ k = (638,2873,3,0) ∨ k = (638,2873,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0638.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P638L1186S5O0.box = b := Option.some.inj (sourceP638L1186S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0001.rowP638L1186S5O0 p w inside
  · subst k
    have same : P638L1502S0O0.box = b := Option.some.inj (sourceP638L1502S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0001.rowP638L1502S0O0 p w inside
  · subst k
    have same : P638L1691S1O0.box = b := Option.some.inj (sourceP638L1691S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0001.rowP638L1691S1O0 p w inside
  · subst k
    have same : P638L1691S2O0.box = b := Option.some.inj (sourceP638L1691S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0001.rowP638L1691S2O0 p w inside
  · subst k
    have same : P638L1691S3O0.box = b := Option.some.inj (sourceP638L1691S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0001.rowP638L1691S3O0 p w inside
  · subst k
    have same : P638L1691S4O0.box = b := Option.some.inj (sourceP638L1691S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0001.rowP638L1691S4O0 p w inside
  · subst k
    have same : P638L1691S5O0.box = b := Option.some.inj (sourceP638L1691S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0001.rowP638L1691S5O0 p w inside
  · subst k
    have same : P638L1691S6O0.box = b := Option.some.inj (sourceP638L1691S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0001.rowP638L1691S6O0 p w inside
  · subst k
    have same : P638L1691S8O0.box = b := Option.some.inj (sourceP638L1691S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0001.rowP638L1691S8O0 p w inside
  · subst k
    have same : P638L1895S0O0.box = b := Option.some.inj (sourceP638L1895S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0001.rowP638L1895S0O0 p w inside
  · subst k
    have same : P638L1895S1O0.box = b := Option.some.inj (sourceP638L1895S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0001.rowP638L1895S1O0 p w inside
  · subst k
    have same : P638L1895S2O0.box = b := Option.some.inj (sourceP638L1895S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0001.rowP638L1895S2O0 p w inside
  · subst k
    have same : P638L1946S0O0.box = b := Option.some.inj (sourceP638L1946S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0001.rowP638L1946S0O0 p w inside
  · subst k
    have same : P638L2567S0O0.box = b := Option.some.inj (sourceP638L2567S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0001.rowP638L2567S0O0 p w inside
  · subst k
    have same : P638L2873S3O0.box = b := Option.some.inj (sourceP638L2873S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0001.rowP638L2873S3O0 p w inside
  · subst k
    have same : P638L2873S4O0.box = b := Option.some.inj (sourceP638L2873S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0001.rowP638L2873S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0638Block0001
