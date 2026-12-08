import Cloud.Route.Crop.AppliedLinksPart0593Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0593Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((593,2003,7,0),P593L2003S7O0.box),((593,2003,8,0),P593L2003S8O0.box),((593,2003,9,0),P593L2003S9O0.box),((593,2003,10,0),P593L2003S10O0.box),((593,2003,11,0),P593L2003S11O0.box),((593,2003,12,0),P593L2003S12O0.box),((593,2011,0,0),P593L2011S0O0.box),((593,2011,1,0),P593L2011S1O0.box),((593,2011,2,0),P593L2011S2O0.box),((593,2011,3,0),P593L2011S3O0.box),((593,2011,4,0),P593L2011S4O0.box),((593,2011,5,0),P593L2011S5O0.box),((593,2011,6,0),P593L2011S6O0.box),((593,2011,7,0),P593L2011S7O0.box),((593,2011,8,0),P593L2011S8O0.box),((593,2012,0,0),P593L2012S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP593L2003S7O0 : source (593,2003,7,0) = some P593L2003S7O0.box := by decide +kernel
theorem sourceP593L2003S8O0 : source (593,2003,8,0) = some P593L2003S8O0.box := by decide +kernel
theorem sourceP593L2003S9O0 : source (593,2003,9,0) = some P593L2003S9O0.box := by decide +kernel
theorem sourceP593L2003S10O0 : source (593,2003,10,0) = some P593L2003S10O0.box := by decide +kernel
theorem sourceP593L2003S11O0 : source (593,2003,11,0) = some P593L2003S11O0.box := by decide +kernel
theorem sourceP593L2003S12O0 : source (593,2003,12,0) = some P593L2003S12O0.box := by decide +kernel
theorem sourceP593L2011S0O0 : source (593,2011,0,0) = some P593L2011S0O0.box := by decide +kernel
theorem sourceP593L2011S1O0 : source (593,2011,1,0) = some P593L2011S1O0.box := by decide +kernel
theorem sourceP593L2011S2O0 : source (593,2011,2,0) = some P593L2011S2O0.box := by decide +kernel
theorem sourceP593L2011S3O0 : source (593,2011,3,0) = some P593L2011S3O0.box := by decide +kernel
theorem sourceP593L2011S4O0 : source (593,2011,4,0) = some P593L2011S4O0.box := by decide +kernel
theorem sourceP593L2011S5O0 : source (593,2011,5,0) = some P593L2011S5O0.box := by decide +kernel
theorem sourceP593L2011S6O0 : source (593,2011,6,0) = some P593L2011S6O0.box := by decide +kernel
theorem sourceP593L2011S7O0 : source (593,2011,7,0) = some P593L2011S7O0.box := by decide +kernel
theorem sourceP593L2011S8O0 : source (593,2011,8,0) = some P593L2011S8O0.box := by decide +kernel
theorem sourceP593L2012S0O0 : source (593,2012,0,0) = some P593L2012S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (593,2003,7,0) ∨ k = (593,2003,8,0) ∨ k = (593,2003,9,0) ∨ k = (593,2003,10,0) ∨ k = (593,2003,11,0) ∨ k = (593,2003,12,0) ∨ k = (593,2011,0,0) ∨ k = (593,2011,1,0) ∨ k = (593,2011,2,0) ∨ k = (593,2011,3,0) ∨ k = (593,2011,4,0) ∨ k = (593,2011,5,0) ∨ k = (593,2011,6,0) ∨ k = (593,2011,7,0) ∨ k = (593,2011,8,0) ∨ k = (593,2012,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0593.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P593L2003S7O0.box = b := Option.some.inj (sourceP593L2003S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0005.rowP593L2003S7O0 p w inside
  · subst k
    have same : P593L2003S8O0.box = b := Option.some.inj (sourceP593L2003S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0005.rowP593L2003S8O0 p w inside
  · subst k
    have same : P593L2003S9O0.box = b := Option.some.inj (sourceP593L2003S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0005.rowP593L2003S9O0 p w inside
  · subst k
    have same : P593L2003S10O0.box = b := Option.some.inj (sourceP593L2003S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0005.rowP593L2003S10O0 p w inside
  · subst k
    have same : P593L2003S11O0.box = b := Option.some.inj (sourceP593L2003S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0005.rowP593L2003S11O0 p w inside
  · subst k
    have same : P593L2003S12O0.box = b := Option.some.inj (sourceP593L2003S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0005.rowP593L2003S12O0 p w inside
  · subst k
    have same : P593L2011S0O0.box = b := Option.some.inj (sourceP593L2011S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0005.rowP593L2011S0O0 p w inside
  · subst k
    have same : P593L2011S1O0.box = b := Option.some.inj (sourceP593L2011S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0005.rowP593L2011S1O0 p w inside
  · subst k
    have same : P593L2011S2O0.box = b := Option.some.inj (sourceP593L2011S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0005.rowP593L2011S2O0 p w inside
  · subst k
    have same : P593L2011S3O0.box = b := Option.some.inj (sourceP593L2011S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0005.rowP593L2011S3O0 p w inside
  · subst k
    have same : P593L2011S4O0.box = b := Option.some.inj (sourceP593L2011S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0005.rowP593L2011S4O0 p w inside
  · subst k
    have same : P593L2011S5O0.box = b := Option.some.inj (sourceP593L2011S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0005.rowP593L2011S5O0 p w inside
  · subst k
    have same : P593L2011S6O0.box = b := Option.some.inj (sourceP593L2011S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0005.rowP593L2011S6O0 p w inside
  · subst k
    have same : P593L2011S7O0.box = b := Option.some.inj (sourceP593L2011S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0005.rowP593L2011S7O0 p w inside
  · subst k
    have same : P593L2011S8O0.box = b := Option.some.inj (sourceP593L2011S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0005.rowP593L2011S8O0 p w inside
  · subst k
    have same : P593L2012S0O0.box = b := Option.some.inj (sourceP593L2012S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0005.rowP593L2012S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0593Block0005
