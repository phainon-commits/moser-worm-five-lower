import Cloud.Route.Crop.AppliedLinksPart0113Block0022
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0022
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,2044,2,0),P113L2044S2O0.box),((113,2044,3,0),P113L2044S3O0.box),((113,2044,4,0),P113L2044S4O0.box),((113,2066,0,0),P113L2066S0O0.box),((113,2066,4,0),P113L2066S4O0.box),((113,2066,5,0),P113L2066S5O0.box),((113,2066,7,0),P113L2066S7O0.box),((113,2066,8,0),P113L2066S8O0.box),((113,2066,9,0),P113L2066S9O0.box),((113,2066,10,0),P113L2066S10O0.box),((113,2066,11,0),P113L2066S11O0.box),((113,2067,0,0),P113L2067S0O0.box),((113,2109,0,0),P113L2109S0O0.box),((113,2109,2,0),P113L2109S2O0.box),((113,2134,2,0),P113L2134S2O0.box),((113,2159,0,0),P113L2159S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L2044S2O0 : source (113,2044,2,0) = some P113L2044S2O0.box := by decide +kernel
theorem sourceP113L2044S3O0 : source (113,2044,3,0) = some P113L2044S3O0.box := by decide +kernel
theorem sourceP113L2044S4O0 : source (113,2044,4,0) = some P113L2044S4O0.box := by decide +kernel
theorem sourceP113L2066S0O0 : source (113,2066,0,0) = some P113L2066S0O0.box := by decide +kernel
theorem sourceP113L2066S4O0 : source (113,2066,4,0) = some P113L2066S4O0.box := by decide +kernel
theorem sourceP113L2066S5O0 : source (113,2066,5,0) = some P113L2066S5O0.box := by decide +kernel
theorem sourceP113L2066S7O0 : source (113,2066,7,0) = some P113L2066S7O0.box := by decide +kernel
theorem sourceP113L2066S8O0 : source (113,2066,8,0) = some P113L2066S8O0.box := by decide +kernel
theorem sourceP113L2066S9O0 : source (113,2066,9,0) = some P113L2066S9O0.box := by decide +kernel
theorem sourceP113L2066S10O0 : source (113,2066,10,0) = some P113L2066S10O0.box := by decide +kernel
theorem sourceP113L2066S11O0 : source (113,2066,11,0) = some P113L2066S11O0.box := by decide +kernel
theorem sourceP113L2067S0O0 : source (113,2067,0,0) = some P113L2067S0O0.box := by decide +kernel
theorem sourceP113L2109S0O0 : source (113,2109,0,0) = some P113L2109S0O0.box := by decide +kernel
theorem sourceP113L2109S2O0 : source (113,2109,2,0) = some P113L2109S2O0.box := by decide +kernel
theorem sourceP113L2134S2O0 : source (113,2134,2,0) = some P113L2134S2O0.box := by decide +kernel
theorem sourceP113L2159S0O0 : source (113,2159,0,0) = some P113L2159S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,2044,2,0) ∨ k = (113,2044,3,0) ∨ k = (113,2044,4,0) ∨ k = (113,2066,0,0) ∨ k = (113,2066,4,0) ∨ k = (113,2066,5,0) ∨ k = (113,2066,7,0) ∨ k = (113,2066,8,0) ∨ k = (113,2066,9,0) ∨ k = (113,2066,10,0) ∨ k = (113,2066,11,0) ∨ k = (113,2067,0,0) ∨ k = (113,2109,0,0) ∨ k = (113,2109,2,0) ∨ k = (113,2134,2,0) ∨ k = (113,2159,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L2044S2O0.box = b := Option.some.inj (sourceP113L2044S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0022.rowP113L2044S2O0 p w inside
  · subst k
    have same : P113L2044S3O0.box = b := Option.some.inj (sourceP113L2044S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0022.rowP113L2044S3O0 p w inside
  · subst k
    have same : P113L2044S4O0.box = b := Option.some.inj (sourceP113L2044S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0022.rowP113L2044S4O0 p w inside
  · subst k
    have same : P113L2066S0O0.box = b := Option.some.inj (sourceP113L2066S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0022.rowP113L2066S0O0 p w inside
  · subst k
    have same : P113L2066S4O0.box = b := Option.some.inj (sourceP113L2066S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0022.rowP113L2066S4O0 p w inside
  · subst k
    have same : P113L2066S5O0.box = b := Option.some.inj (sourceP113L2066S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0022.rowP113L2066S5O0 p w inside
  · subst k
    have same : P113L2066S7O0.box = b := Option.some.inj (sourceP113L2066S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0022.rowP113L2066S7O0 p w inside
  · subst k
    have same : P113L2066S8O0.box = b := Option.some.inj (sourceP113L2066S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0022.rowP113L2066S8O0 p w inside
  · subst k
    have same : P113L2066S9O0.box = b := Option.some.inj (sourceP113L2066S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0022.rowP113L2066S9O0 p w inside
  · subst k
    have same : P113L2066S10O0.box = b := Option.some.inj (sourceP113L2066S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0022.rowP113L2066S10O0 p w inside
  · subst k
    have same : P113L2066S11O0.box = b := Option.some.inj (sourceP113L2066S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0022.rowP113L2066S11O0 p w inside
  · subst k
    have same : P113L2067S0O0.box = b := Option.some.inj (sourceP113L2067S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0022.rowP113L2067S0O0 p w inside
  · subst k
    have same : P113L2109S0O0.box = b := Option.some.inj (sourceP113L2109S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0022.rowP113L2109S0O0 p w inside
  · subst k
    have same : P113L2109S2O0.box = b := Option.some.inj (sourceP113L2109S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0022.rowP113L2109S2O0 p w inside
  · subst k
    have same : P113L2134S2O0.box = b := Option.some.inj (sourceP113L2134S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0022.rowP113L2134S2O0 p w inside
  · subst k
    have same : P113L2159S0O0.box = b := Option.some.inj (sourceP113L2159S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0022.rowP113L2159S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0022
