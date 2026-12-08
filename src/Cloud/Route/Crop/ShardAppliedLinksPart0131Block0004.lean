import Cloud.Route.Crop.AppliedLinksPart0131Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0131Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((131,1724,2,0),P131L1724S2O0.box),((131,1724,3,0),P131L1724S3O0.box),((131,1724,4,0),P131L1724S4O0.box),((131,1724,5,0),P131L1724S5O0.box),((131,1724,6,0),P131L1724S6O0.box),((131,1724,7,0),P131L1724S7O0.box),((131,1738,0,0),P131L1738S0O0.box),((131,1738,1,0),P131L1738S1O0.box),((131,1738,2,0),P131L1738S2O0.box),((131,1738,3,0),P131L1738S3O0.box),((131,1738,4,0),P131L1738S4O0.box),((131,1738,5,0),P131L1738S5O0.box),((131,1760,0,0),P131L1760S0O0.box),((131,1907,0,0),P131L1907S0O0.box),((131,1907,1,0),P131L1907S1O0.box),((131,2193,0,0),P131L2193S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP131L1724S2O0 : source (131,1724,2,0) = some P131L1724S2O0.box := by decide +kernel
theorem sourceP131L1724S3O0 : source (131,1724,3,0) = some P131L1724S3O0.box := by decide +kernel
theorem sourceP131L1724S4O0 : source (131,1724,4,0) = some P131L1724S4O0.box := by decide +kernel
theorem sourceP131L1724S5O0 : source (131,1724,5,0) = some P131L1724S5O0.box := by decide +kernel
theorem sourceP131L1724S6O0 : source (131,1724,6,0) = some P131L1724S6O0.box := by decide +kernel
theorem sourceP131L1724S7O0 : source (131,1724,7,0) = some P131L1724S7O0.box := by decide +kernel
theorem sourceP131L1738S0O0 : source (131,1738,0,0) = some P131L1738S0O0.box := by decide +kernel
theorem sourceP131L1738S1O0 : source (131,1738,1,0) = some P131L1738S1O0.box := by decide +kernel
theorem sourceP131L1738S2O0 : source (131,1738,2,0) = some P131L1738S2O0.box := by decide +kernel
theorem sourceP131L1738S3O0 : source (131,1738,3,0) = some P131L1738S3O0.box := by decide +kernel
theorem sourceP131L1738S4O0 : source (131,1738,4,0) = some P131L1738S4O0.box := by decide +kernel
theorem sourceP131L1738S5O0 : source (131,1738,5,0) = some P131L1738S5O0.box := by decide +kernel
theorem sourceP131L1760S0O0 : source (131,1760,0,0) = some P131L1760S0O0.box := by decide +kernel
theorem sourceP131L1907S0O0 : source (131,1907,0,0) = some P131L1907S0O0.box := by decide +kernel
theorem sourceP131L1907S1O0 : source (131,1907,1,0) = some P131L1907S1O0.box := by decide +kernel
theorem sourceP131L2193S0O0 : source (131,2193,0,0) = some P131L2193S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (131,1724,2,0) ∨ k = (131,1724,3,0) ∨ k = (131,1724,4,0) ∨ k = (131,1724,5,0) ∨ k = (131,1724,6,0) ∨ k = (131,1724,7,0) ∨ k = (131,1738,0,0) ∨ k = (131,1738,1,0) ∨ k = (131,1738,2,0) ∨ k = (131,1738,3,0) ∨ k = (131,1738,4,0) ∨ k = (131,1738,5,0) ∨ k = (131,1760,0,0) ∨ k = (131,1907,0,0) ∨ k = (131,1907,1,0) ∨ k = (131,2193,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0131.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P131L1724S2O0.box = b := Option.some.inj (sourceP131L1724S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0004.rowP131L1724S2O0 p w inside
  · subst k
    have same : P131L1724S3O0.box = b := Option.some.inj (sourceP131L1724S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0004.rowP131L1724S3O0 p w inside
  · subst k
    have same : P131L1724S4O0.box = b := Option.some.inj (sourceP131L1724S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0004.rowP131L1724S4O0 p w inside
  · subst k
    have same : P131L1724S5O0.box = b := Option.some.inj (sourceP131L1724S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0004.rowP131L1724S5O0 p w inside
  · subst k
    have same : P131L1724S6O0.box = b := Option.some.inj (sourceP131L1724S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0004.rowP131L1724S6O0 p w inside
  · subst k
    have same : P131L1724S7O0.box = b := Option.some.inj (sourceP131L1724S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0004.rowP131L1724S7O0 p w inside
  · subst k
    have same : P131L1738S0O0.box = b := Option.some.inj (sourceP131L1738S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0004.rowP131L1738S0O0 p w inside
  · subst k
    have same : P131L1738S1O0.box = b := Option.some.inj (sourceP131L1738S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0004.rowP131L1738S1O0 p w inside
  · subst k
    have same : P131L1738S2O0.box = b := Option.some.inj (sourceP131L1738S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0004.rowP131L1738S2O0 p w inside
  · subst k
    have same : P131L1738S3O0.box = b := Option.some.inj (sourceP131L1738S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0004.rowP131L1738S3O0 p w inside
  · subst k
    have same : P131L1738S4O0.box = b := Option.some.inj (sourceP131L1738S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0004.rowP131L1738S4O0 p w inside
  · subst k
    have same : P131L1738S5O0.box = b := Option.some.inj (sourceP131L1738S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0004.rowP131L1738S5O0 p w inside
  · subst k
    have same : P131L1760S0O0.box = b := Option.some.inj (sourceP131L1760S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0004.rowP131L1760S0O0 p w inside
  · subst k
    have same : P131L1907S0O0.box = b := Option.some.inj (sourceP131L1907S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0004.rowP131L1907S0O0 p w inside
  · subst k
    have same : P131L1907S1O0.box = b := Option.some.inj (sourceP131L1907S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0004.rowP131L1907S1O0 p w inside
  · subst k
    have same : P131L2193S0O0.box = b := Option.some.inj (sourceP131L2193S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0004.rowP131L2193S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0131Block0004
