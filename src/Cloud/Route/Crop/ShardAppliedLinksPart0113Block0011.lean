import Cloud.Route.Crop.AppliedLinksPart0113Block0011
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,1084,3,0),P113L1084S3O0.box),((113,1084,4,0),P113L1084S4O0.box),((113,1084,5,0),P113L1084S5O0.box),((113,1084,6,0),P113L1084S6O0.box),((113,1084,7,0),P113L1084S7O0.box),((113,1084,8,0),P113L1084S8O0.box),((113,1084,9,0),P113L1084S9O0.box),((113,1084,10,0),P113L1084S10O0.box),((113,1084,11,0),P113L1084S11O0.box),((113,1084,12,0),P113L1084S12O0.box),((113,1108,0,0),P113L1108S0O0.box),((113,1108,1,0),P113L1108S1O0.box),((113,1110,1,0),P113L1110S1O0.box),((113,1110,2,0),P113L1110S2O0.box),((113,1110,4,0),P113L1110S4O0.box),((113,1110,5,0),P113L1110S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L1084S3O0 : source (113,1084,3,0) = some P113L1084S3O0.box := by decide +kernel
theorem sourceP113L1084S4O0 : source (113,1084,4,0) = some P113L1084S4O0.box := by decide +kernel
theorem sourceP113L1084S5O0 : source (113,1084,5,0) = some P113L1084S5O0.box := by decide +kernel
theorem sourceP113L1084S6O0 : source (113,1084,6,0) = some P113L1084S6O0.box := by decide +kernel
theorem sourceP113L1084S7O0 : source (113,1084,7,0) = some P113L1084S7O0.box := by decide +kernel
theorem sourceP113L1084S8O0 : source (113,1084,8,0) = some P113L1084S8O0.box := by decide +kernel
theorem sourceP113L1084S9O0 : source (113,1084,9,0) = some P113L1084S9O0.box := by decide +kernel
theorem sourceP113L1084S10O0 : source (113,1084,10,0) = some P113L1084S10O0.box := by decide +kernel
theorem sourceP113L1084S11O0 : source (113,1084,11,0) = some P113L1084S11O0.box := by decide +kernel
theorem sourceP113L1084S12O0 : source (113,1084,12,0) = some P113L1084S12O0.box := by decide +kernel
theorem sourceP113L1108S0O0 : source (113,1108,0,0) = some P113L1108S0O0.box := by decide +kernel
theorem sourceP113L1108S1O0 : source (113,1108,1,0) = some P113L1108S1O0.box := by decide +kernel
theorem sourceP113L1110S1O0 : source (113,1110,1,0) = some P113L1110S1O0.box := by decide +kernel
theorem sourceP113L1110S2O0 : source (113,1110,2,0) = some P113L1110S2O0.box := by decide +kernel
theorem sourceP113L1110S4O0 : source (113,1110,4,0) = some P113L1110S4O0.box := by decide +kernel
theorem sourceP113L1110S5O0 : source (113,1110,5,0) = some P113L1110S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,1084,3,0) ∨ k = (113,1084,4,0) ∨ k = (113,1084,5,0) ∨ k = (113,1084,6,0) ∨ k = (113,1084,7,0) ∨ k = (113,1084,8,0) ∨ k = (113,1084,9,0) ∨ k = (113,1084,10,0) ∨ k = (113,1084,11,0) ∨ k = (113,1084,12,0) ∨ k = (113,1108,0,0) ∨ k = (113,1108,1,0) ∨ k = (113,1110,1,0) ∨ k = (113,1110,2,0) ∨ k = (113,1110,4,0) ∨ k = (113,1110,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L1084S3O0.box = b := Option.some.inj (sourceP113L1084S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0011.rowP113L1084S3O0 p w inside
  · subst k
    have same : P113L1084S4O0.box = b := Option.some.inj (sourceP113L1084S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0011.rowP113L1084S4O0 p w inside
  · subst k
    have same : P113L1084S5O0.box = b := Option.some.inj (sourceP113L1084S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0011.rowP113L1084S5O0 p w inside
  · subst k
    have same : P113L1084S6O0.box = b := Option.some.inj (sourceP113L1084S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0011.rowP113L1084S6O0 p w inside
  · subst k
    have same : P113L1084S7O0.box = b := Option.some.inj (sourceP113L1084S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0011.rowP113L1084S7O0 p w inside
  · subst k
    have same : P113L1084S8O0.box = b := Option.some.inj (sourceP113L1084S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0011.rowP113L1084S8O0 p w inside
  · subst k
    have same : P113L1084S9O0.box = b := Option.some.inj (sourceP113L1084S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0011.rowP113L1084S9O0 p w inside
  · subst k
    have same : P113L1084S10O0.box = b := Option.some.inj (sourceP113L1084S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0011.rowP113L1084S10O0 p w inside
  · subst k
    have same : P113L1084S11O0.box = b := Option.some.inj (sourceP113L1084S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0011.rowP113L1084S11O0 p w inside
  · subst k
    have same : P113L1084S12O0.box = b := Option.some.inj (sourceP113L1084S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0011.rowP113L1084S12O0 p w inside
  · subst k
    have same : P113L1108S0O0.box = b := Option.some.inj (sourceP113L1108S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0011.rowP113L1108S0O0 p w inside
  · subst k
    have same : P113L1108S1O0.box = b := Option.some.inj (sourceP113L1108S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0011.rowP113L1108S1O0 p w inside
  · subst k
    have same : P113L1110S1O0.box = b := Option.some.inj (sourceP113L1110S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0011.rowP113L1110S1O0 p w inside
  · subst k
    have same : P113L1110S2O0.box = b := Option.some.inj (sourceP113L1110S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0011.rowP113L1110S2O0 p w inside
  · subst k
    have same : P113L1110S4O0.box = b := Option.some.inj (sourceP113L1110S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0011.rowP113L1110S4O0 p w inside
  · subst k
    have same : P113L1110S5O0.box = b := Option.some.inj (sourceP113L1110S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0011.rowP113L1110S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0011
