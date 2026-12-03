import Cloud.Route.Crop.AppliedLinksPart0113Block0021
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0021
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,1781,40,0),P113L1781S40O0.box),((113,1781,44,0),P113L1781S44O0.box),((113,1781,46,0),P113L1781S46O0.box),((113,1787,1,0),P113L1787S1O0.box),((113,1810,5,0),P113L1810S5O0.box),((113,1837,0,0),P113L1837S0O0.box),((113,1837,1,0),P113L1837S1O0.box),((113,1882,5,0),P113L1882S5O0.box),((113,1893,0,0),P113L1893S0O0.box),((113,1893,2,0),P113L1893S2O0.box),((113,1895,1,0),P113L1895S1O0.box),((113,1911,1,0),P113L1911S1O0.box),((113,1911,2,0),P113L1911S2O0.box),((113,1973,0,0),P113L1973S0O0.box),((113,1973,2,0),P113L1973S2O0.box),((113,1973,3,0),P113L1973S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L1781S40O0 : source (113,1781,40,0) = some P113L1781S40O0.box := by decide +kernel
theorem sourceP113L1781S44O0 : source (113,1781,44,0) = some P113L1781S44O0.box := by decide +kernel
theorem sourceP113L1781S46O0 : source (113,1781,46,0) = some P113L1781S46O0.box := by decide +kernel
theorem sourceP113L1787S1O0 : source (113,1787,1,0) = some P113L1787S1O0.box := by decide +kernel
theorem sourceP113L1810S5O0 : source (113,1810,5,0) = some P113L1810S5O0.box := by decide +kernel
theorem sourceP113L1837S0O0 : source (113,1837,0,0) = some P113L1837S0O0.box := by decide +kernel
theorem sourceP113L1837S1O0 : source (113,1837,1,0) = some P113L1837S1O0.box := by decide +kernel
theorem sourceP113L1882S5O0 : source (113,1882,5,0) = some P113L1882S5O0.box := by decide +kernel
theorem sourceP113L1893S0O0 : source (113,1893,0,0) = some P113L1893S0O0.box := by decide +kernel
theorem sourceP113L1893S2O0 : source (113,1893,2,0) = some P113L1893S2O0.box := by decide +kernel
theorem sourceP113L1895S1O0 : source (113,1895,1,0) = some P113L1895S1O0.box := by decide +kernel
theorem sourceP113L1911S1O0 : source (113,1911,1,0) = some P113L1911S1O0.box := by decide +kernel
theorem sourceP113L1911S2O0 : source (113,1911,2,0) = some P113L1911S2O0.box := by decide +kernel
theorem sourceP113L1973S0O0 : source (113,1973,0,0) = some P113L1973S0O0.box := by decide +kernel
theorem sourceP113L1973S2O0 : source (113,1973,2,0) = some P113L1973S2O0.box := by decide +kernel
theorem sourceP113L1973S3O0 : source (113,1973,3,0) = some P113L1973S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,1781,40,0) ∨ k = (113,1781,44,0) ∨ k = (113,1781,46,0) ∨ k = (113,1787,1,0) ∨ k = (113,1810,5,0) ∨ k = (113,1837,0,0) ∨ k = (113,1837,1,0) ∨ k = (113,1882,5,0) ∨ k = (113,1893,0,0) ∨ k = (113,1893,2,0) ∨ k = (113,1895,1,0) ∨ k = (113,1911,1,0) ∨ k = (113,1911,2,0) ∨ k = (113,1973,0,0) ∨ k = (113,1973,2,0) ∨ k = (113,1973,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L1781S40O0.box = b := Option.some.inj (sourceP113L1781S40O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0021.rowP113L1781S40O0 p w inside
  · subst k
    have same : P113L1781S44O0.box = b := Option.some.inj (sourceP113L1781S44O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0021.rowP113L1781S44O0 p w inside
  · subst k
    have same : P113L1781S46O0.box = b := Option.some.inj (sourceP113L1781S46O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0021.rowP113L1781S46O0 p w inside
  · subst k
    have same : P113L1787S1O0.box = b := Option.some.inj (sourceP113L1787S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0021.rowP113L1787S1O0 p w inside
  · subst k
    have same : P113L1810S5O0.box = b := Option.some.inj (sourceP113L1810S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0021.rowP113L1810S5O0 p w inside
  · subst k
    have same : P113L1837S0O0.box = b := Option.some.inj (sourceP113L1837S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0021.rowP113L1837S0O0 p w inside
  · subst k
    have same : P113L1837S1O0.box = b := Option.some.inj (sourceP113L1837S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0021.rowP113L1837S1O0 p w inside
  · subst k
    have same : P113L1882S5O0.box = b := Option.some.inj (sourceP113L1882S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0021.rowP113L1882S5O0 p w inside
  · subst k
    have same : P113L1893S0O0.box = b := Option.some.inj (sourceP113L1893S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0021.rowP113L1893S0O0 p w inside
  · subst k
    have same : P113L1893S2O0.box = b := Option.some.inj (sourceP113L1893S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0021.rowP113L1893S2O0 p w inside
  · subst k
    have same : P113L1895S1O0.box = b := Option.some.inj (sourceP113L1895S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0021.rowP113L1895S1O0 p w inside
  · subst k
    have same : P113L1911S1O0.box = b := Option.some.inj (sourceP113L1911S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0021.rowP113L1911S1O0 p w inside
  · subst k
    have same : P113L1911S2O0.box = b := Option.some.inj (sourceP113L1911S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0021.rowP113L1911S2O0 p w inside
  · subst k
    have same : P113L1973S0O0.box = b := Option.some.inj (sourceP113L1973S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0021.rowP113L1973S0O0 p w inside
  · subst k
    have same : P113L1973S2O0.box = b := Option.some.inj (sourceP113L1973S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0021.rowP113L1973S2O0 p w inside
  · subst k
    have same : P113L1973S3O0.box = b := Option.some.inj (sourceP113L1973S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0021.rowP113L1973S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0021
