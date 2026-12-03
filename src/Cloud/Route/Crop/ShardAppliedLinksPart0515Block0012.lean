import Cloud.Route.Crop.AppliedLinksPart0515Block0012
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((515,1757,1,0),P515L1757S1O0.box),((515,1763,0,0),P515L1763S0O0.box),((515,1784,0,0),P515L1784S0O0.box),((515,1784,1,0),P515L1784S1O0.box),((515,1790,2,0),P515L1790S2O0.box),((515,1790,5,0),P515L1790S5O0.box),((515,1790,10,0),P515L1790S10O0.box),((515,1801,0,0),P515L1801S0O0.box),((515,1844,2,0),P515L1844S2O0.box),((515,1844,3,0),P515L1844S3O0.box),((515,1844,4,0),P515L1844S4O0.box),((515,1844,5,0),P515L1844S5O0.box),((515,1854,2,0),P515L1854S2O0.box),((515,1854,3,0),P515L1854S3O0.box),((515,1854,4,0),P515L1854S4O0.box),((515,1854,5,0),P515L1854S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP515L1757S1O0 : source (515,1757,1,0) = some P515L1757S1O0.box := by decide +kernel
theorem sourceP515L1763S0O0 : source (515,1763,0,0) = some P515L1763S0O0.box := by decide +kernel
theorem sourceP515L1784S0O0 : source (515,1784,0,0) = some P515L1784S0O0.box := by decide +kernel
theorem sourceP515L1784S1O0 : source (515,1784,1,0) = some P515L1784S1O0.box := by decide +kernel
theorem sourceP515L1790S2O0 : source (515,1790,2,0) = some P515L1790S2O0.box := by decide +kernel
theorem sourceP515L1790S5O0 : source (515,1790,5,0) = some P515L1790S5O0.box := by decide +kernel
theorem sourceP515L1790S10O0 : source (515,1790,10,0) = some P515L1790S10O0.box := by decide +kernel
theorem sourceP515L1801S0O0 : source (515,1801,0,0) = some P515L1801S0O0.box := by decide +kernel
theorem sourceP515L1844S2O0 : source (515,1844,2,0) = some P515L1844S2O0.box := by decide +kernel
theorem sourceP515L1844S3O0 : source (515,1844,3,0) = some P515L1844S3O0.box := by decide +kernel
theorem sourceP515L1844S4O0 : source (515,1844,4,0) = some P515L1844S4O0.box := by decide +kernel
theorem sourceP515L1844S5O0 : source (515,1844,5,0) = some P515L1844S5O0.box := by decide +kernel
theorem sourceP515L1854S2O0 : source (515,1854,2,0) = some P515L1854S2O0.box := by decide +kernel
theorem sourceP515L1854S3O0 : source (515,1854,3,0) = some P515L1854S3O0.box := by decide +kernel
theorem sourceP515L1854S4O0 : source (515,1854,4,0) = some P515L1854S4O0.box := by decide +kernel
theorem sourceP515L1854S5O0 : source (515,1854,5,0) = some P515L1854S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (515,1757,1,0) ∨ k = (515,1763,0,0) ∨ k = (515,1784,0,0) ∨ k = (515,1784,1,0) ∨ k = (515,1790,2,0) ∨ k = (515,1790,5,0) ∨ k = (515,1790,10,0) ∨ k = (515,1801,0,0) ∨ k = (515,1844,2,0) ∨ k = (515,1844,3,0) ∨ k = (515,1844,4,0) ∨ k = (515,1844,5,0) ∨ k = (515,1854,2,0) ∨ k = (515,1854,3,0) ∨ k = (515,1854,4,0) ∨ k = (515,1854,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0515.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P515L1757S1O0.box = b := Option.some.inj (sourceP515L1757S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0012.rowP515L1757S1O0 p w inside
  · subst k
    have same : P515L1763S0O0.box = b := Option.some.inj (sourceP515L1763S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0012.rowP515L1763S0O0 p w inside
  · subst k
    have same : P515L1784S0O0.box = b := Option.some.inj (sourceP515L1784S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0012.rowP515L1784S0O0 p w inside
  · subst k
    have same : P515L1784S1O0.box = b := Option.some.inj (sourceP515L1784S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0012.rowP515L1784S1O0 p w inside
  · subst k
    have same : P515L1790S2O0.box = b := Option.some.inj (sourceP515L1790S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0012.rowP515L1790S2O0 p w inside
  · subst k
    have same : P515L1790S5O0.box = b := Option.some.inj (sourceP515L1790S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0012.rowP515L1790S5O0 p w inside
  · subst k
    have same : P515L1790S10O0.box = b := Option.some.inj (sourceP515L1790S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0012.rowP515L1790S10O0 p w inside
  · subst k
    have same : P515L1801S0O0.box = b := Option.some.inj (sourceP515L1801S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0012.rowP515L1801S0O0 p w inside
  · subst k
    have same : P515L1844S2O0.box = b := Option.some.inj (sourceP515L1844S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0012.rowP515L1844S2O0 p w inside
  · subst k
    have same : P515L1844S3O0.box = b := Option.some.inj (sourceP515L1844S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0012.rowP515L1844S3O0 p w inside
  · subst k
    have same : P515L1844S4O0.box = b := Option.some.inj (sourceP515L1844S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0012.rowP515L1844S4O0 p w inside
  · subst k
    have same : P515L1844S5O0.box = b := Option.some.inj (sourceP515L1844S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0012.rowP515L1844S5O0 p w inside
  · subst k
    have same : P515L1854S2O0.box = b := Option.some.inj (sourceP515L1854S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0012.rowP515L1854S2O0 p w inside
  · subst k
    have same : P515L1854S3O0.box = b := Option.some.inj (sourceP515L1854S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0012.rowP515L1854S3O0 p w inside
  · subst k
    have same : P515L1854S4O0.box = b := Option.some.inj (sourceP515L1854S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0012.rowP515L1854S4O0 p w inside
  · subst k
    have same : P515L1854S5O0.box = b := Option.some.inj (sourceP515L1854S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0012.rowP515L1854S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0012
