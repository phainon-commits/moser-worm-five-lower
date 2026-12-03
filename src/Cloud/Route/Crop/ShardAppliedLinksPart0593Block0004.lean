import Cloud.Route.Crop.AppliedLinksPart0593Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0593Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((593,1995,1,0),P593L1995S1O0.box),((593,1999,0,0),P593L1999S0O0.box),((593,1999,1,0),P593L1999S1O0.box),((593,1999,3,0),P593L1999S3O0.box),((593,1999,4,0),P593L1999S4O0.box),((593,1999,5,0),P593L1999S5O0.box),((593,1999,6,0),P593L1999S6O0.box),((593,2002,0,0),P593L2002S0O0.box),((593,2002,1,0),P593L2002S1O0.box),((593,2003,0,0),P593L2003S0O0.box),((593,2003,1,0),P593L2003S1O0.box),((593,2003,2,0),P593L2003S2O0.box),((593,2003,3,0),P593L2003S3O0.box),((593,2003,4,0),P593L2003S4O0.box),((593,2003,5,0),P593L2003S5O0.box),((593,2003,6,0),P593L2003S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP593L1995S1O0 : source (593,1995,1,0) = some P593L1995S1O0.box := by decide +kernel
theorem sourceP593L1999S0O0 : source (593,1999,0,0) = some P593L1999S0O0.box := by decide +kernel
theorem sourceP593L1999S1O0 : source (593,1999,1,0) = some P593L1999S1O0.box := by decide +kernel
theorem sourceP593L1999S3O0 : source (593,1999,3,0) = some P593L1999S3O0.box := by decide +kernel
theorem sourceP593L1999S4O0 : source (593,1999,4,0) = some P593L1999S4O0.box := by decide +kernel
theorem sourceP593L1999S5O0 : source (593,1999,5,0) = some P593L1999S5O0.box := by decide +kernel
theorem sourceP593L1999S6O0 : source (593,1999,6,0) = some P593L1999S6O0.box := by decide +kernel
theorem sourceP593L2002S0O0 : source (593,2002,0,0) = some P593L2002S0O0.box := by decide +kernel
theorem sourceP593L2002S1O0 : source (593,2002,1,0) = some P593L2002S1O0.box := by decide +kernel
theorem sourceP593L2003S0O0 : source (593,2003,0,0) = some P593L2003S0O0.box := by decide +kernel
theorem sourceP593L2003S1O0 : source (593,2003,1,0) = some P593L2003S1O0.box := by decide +kernel
theorem sourceP593L2003S2O0 : source (593,2003,2,0) = some P593L2003S2O0.box := by decide +kernel
theorem sourceP593L2003S3O0 : source (593,2003,3,0) = some P593L2003S3O0.box := by decide +kernel
theorem sourceP593L2003S4O0 : source (593,2003,4,0) = some P593L2003S4O0.box := by decide +kernel
theorem sourceP593L2003S5O0 : source (593,2003,5,0) = some P593L2003S5O0.box := by decide +kernel
theorem sourceP593L2003S6O0 : source (593,2003,6,0) = some P593L2003S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (593,1995,1,0) ∨ k = (593,1999,0,0) ∨ k = (593,1999,1,0) ∨ k = (593,1999,3,0) ∨ k = (593,1999,4,0) ∨ k = (593,1999,5,0) ∨ k = (593,1999,6,0) ∨ k = (593,2002,0,0) ∨ k = (593,2002,1,0) ∨ k = (593,2003,0,0) ∨ k = (593,2003,1,0) ∨ k = (593,2003,2,0) ∨ k = (593,2003,3,0) ∨ k = (593,2003,4,0) ∨ k = (593,2003,5,0) ∨ k = (593,2003,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0593.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P593L1995S1O0.box = b := Option.some.inj (sourceP593L1995S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0004.rowP593L1995S1O0 p w inside
  · subst k
    have same : P593L1999S0O0.box = b := Option.some.inj (sourceP593L1999S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0004.rowP593L1999S0O0 p w inside
  · subst k
    have same : P593L1999S1O0.box = b := Option.some.inj (sourceP593L1999S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0004.rowP593L1999S1O0 p w inside
  · subst k
    have same : P593L1999S3O0.box = b := Option.some.inj (sourceP593L1999S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0004.rowP593L1999S3O0 p w inside
  · subst k
    have same : P593L1999S4O0.box = b := Option.some.inj (sourceP593L1999S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0004.rowP593L1999S4O0 p w inside
  · subst k
    have same : P593L1999S5O0.box = b := Option.some.inj (sourceP593L1999S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0004.rowP593L1999S5O0 p w inside
  · subst k
    have same : P593L1999S6O0.box = b := Option.some.inj (sourceP593L1999S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0004.rowP593L1999S6O0 p w inside
  · subst k
    have same : P593L2002S0O0.box = b := Option.some.inj (sourceP593L2002S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0004.rowP593L2002S0O0 p w inside
  · subst k
    have same : P593L2002S1O0.box = b := Option.some.inj (sourceP593L2002S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0004.rowP593L2002S1O0 p w inside
  · subst k
    have same : P593L2003S0O0.box = b := Option.some.inj (sourceP593L2003S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0004.rowP593L2003S0O0 p w inside
  · subst k
    have same : P593L2003S1O0.box = b := Option.some.inj (sourceP593L2003S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0004.rowP593L2003S1O0 p w inside
  · subst k
    have same : P593L2003S2O0.box = b := Option.some.inj (sourceP593L2003S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0004.rowP593L2003S2O0 p w inside
  · subst k
    have same : P593L2003S3O0.box = b := Option.some.inj (sourceP593L2003S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0004.rowP593L2003S3O0 p w inside
  · subst k
    have same : P593L2003S4O0.box = b := Option.some.inj (sourceP593L2003S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0004.rowP593L2003S4O0 p w inside
  · subst k
    have same : P593L2003S5O0.box = b := Option.some.inj (sourceP593L2003S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0004.rowP593L2003S5O0 p w inside
  · subst k
    have same : P593L2003S6O0.box = b := Option.some.inj (sourceP593L2003S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0004.rowP593L2003S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0593Block0004
