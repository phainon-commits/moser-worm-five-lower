import Cloud.Route.Crop.AppliedLinksPart0515Block0014
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((515,2012,2,0),P515L2012S2O0.box),((515,2012,4,0),P515L2012S4O0.box),((515,2012,6,0),P515L2012S6O0.box),((515,2039,2,0),P515L2039S2O0.box),((515,2039,3,0),P515L2039S3O0.box),((515,2039,4,0),P515L2039S4O0.box),((515,2039,5,0),P515L2039S5O0.box),((515,2039,6,0),P515L2039S6O0.box),((515,2039,7,0),P515L2039S7O0.box),((515,2039,8,0),P515L2039S8O0.box),((515,2039,9,0),P515L2039S9O0.box),((515,2039,10,0),P515L2039S10O0.box),((515,2087,0,0),P515L2087S0O0.box),((515,2087,1,0),P515L2087S1O0.box),((515,2087,2,0),P515L2087S2O0.box),((515,2087,3,0),P515L2087S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP515L2012S2O0 : source (515,2012,2,0) = some P515L2012S2O0.box := by decide +kernel
theorem sourceP515L2012S4O0 : source (515,2012,4,0) = some P515L2012S4O0.box := by decide +kernel
theorem sourceP515L2012S6O0 : source (515,2012,6,0) = some P515L2012S6O0.box := by decide +kernel
theorem sourceP515L2039S2O0 : source (515,2039,2,0) = some P515L2039S2O0.box := by decide +kernel
theorem sourceP515L2039S3O0 : source (515,2039,3,0) = some P515L2039S3O0.box := by decide +kernel
theorem sourceP515L2039S4O0 : source (515,2039,4,0) = some P515L2039S4O0.box := by decide +kernel
theorem sourceP515L2039S5O0 : source (515,2039,5,0) = some P515L2039S5O0.box := by decide +kernel
theorem sourceP515L2039S6O0 : source (515,2039,6,0) = some P515L2039S6O0.box := by decide +kernel
theorem sourceP515L2039S7O0 : source (515,2039,7,0) = some P515L2039S7O0.box := by decide +kernel
theorem sourceP515L2039S8O0 : source (515,2039,8,0) = some P515L2039S8O0.box := by decide +kernel
theorem sourceP515L2039S9O0 : source (515,2039,9,0) = some P515L2039S9O0.box := by decide +kernel
theorem sourceP515L2039S10O0 : source (515,2039,10,0) = some P515L2039S10O0.box := by decide +kernel
theorem sourceP515L2087S0O0 : source (515,2087,0,0) = some P515L2087S0O0.box := by decide +kernel
theorem sourceP515L2087S1O0 : source (515,2087,1,0) = some P515L2087S1O0.box := by decide +kernel
theorem sourceP515L2087S2O0 : source (515,2087,2,0) = some P515L2087S2O0.box := by decide +kernel
theorem sourceP515L2087S3O0 : source (515,2087,3,0) = some P515L2087S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (515,2012,2,0) ∨ k = (515,2012,4,0) ∨ k = (515,2012,6,0) ∨ k = (515,2039,2,0) ∨ k = (515,2039,3,0) ∨ k = (515,2039,4,0) ∨ k = (515,2039,5,0) ∨ k = (515,2039,6,0) ∨ k = (515,2039,7,0) ∨ k = (515,2039,8,0) ∨ k = (515,2039,9,0) ∨ k = (515,2039,10,0) ∨ k = (515,2087,0,0) ∨ k = (515,2087,1,0) ∨ k = (515,2087,2,0) ∨ k = (515,2087,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0515.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P515L2012S2O0.box = b := Option.some.inj (sourceP515L2012S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0014.rowP515L2012S2O0 p w inside
  · subst k
    have same : P515L2012S4O0.box = b := Option.some.inj (sourceP515L2012S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0014.rowP515L2012S4O0 p w inside
  · subst k
    have same : P515L2012S6O0.box = b := Option.some.inj (sourceP515L2012S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0014.rowP515L2012S6O0 p w inside
  · subst k
    have same : P515L2039S2O0.box = b := Option.some.inj (sourceP515L2039S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0014.rowP515L2039S2O0 p w inside
  · subst k
    have same : P515L2039S3O0.box = b := Option.some.inj (sourceP515L2039S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0014.rowP515L2039S3O0 p w inside
  · subst k
    have same : P515L2039S4O0.box = b := Option.some.inj (sourceP515L2039S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0014.rowP515L2039S4O0 p w inside
  · subst k
    have same : P515L2039S5O0.box = b := Option.some.inj (sourceP515L2039S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0014.rowP515L2039S5O0 p w inside
  · subst k
    have same : P515L2039S6O0.box = b := Option.some.inj (sourceP515L2039S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0014.rowP515L2039S6O0 p w inside
  · subst k
    have same : P515L2039S7O0.box = b := Option.some.inj (sourceP515L2039S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0014.rowP515L2039S7O0 p w inside
  · subst k
    have same : P515L2039S8O0.box = b := Option.some.inj (sourceP515L2039S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0014.rowP515L2039S8O0 p w inside
  · subst k
    have same : P515L2039S9O0.box = b := Option.some.inj (sourceP515L2039S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0014.rowP515L2039S9O0 p w inside
  · subst k
    have same : P515L2039S10O0.box = b := Option.some.inj (sourceP515L2039S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0014.rowP515L2039S10O0 p w inside
  · subst k
    have same : P515L2087S0O0.box = b := Option.some.inj (sourceP515L2087S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0014.rowP515L2087S0O0 p w inside
  · subst k
    have same : P515L2087S1O0.box = b := Option.some.inj (sourceP515L2087S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0014.rowP515L2087S1O0 p w inside
  · subst k
    have same : P515L2087S2O0.box = b := Option.some.inj (sourceP515L2087S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0014.rowP515L2087S2O0 p w inside
  · subst k
    have same : P515L2087S3O0.box = b := Option.some.inj (sourceP515L2087S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0014.rowP515L2087S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0014
