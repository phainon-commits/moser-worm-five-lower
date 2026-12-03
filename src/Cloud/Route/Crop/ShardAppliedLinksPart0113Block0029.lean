import Cloud.Route.Crop.AppliedLinksPart0113Block0029
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0029
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,3064,6,0),P113L3064S6O0.box),((113,3064,7,0),P113L3064S7O0.box),((113,3064,8,0),P113L3064S8O0.box),((113,3064,9,0),P113L3064S9O0.box),((113,3168,2,0),P113L3168S2O0.box),((113,3168,3,0),P113L3168S3O0.box),((113,3170,0,0),P113L3170S0O0.box),((113,3317,0,0),P113L3317S0O0.box),((113,3347,0,0),P113L3347S0O0.box),((113,3379,3,0),P113L3379S3O0.box),((113,3381,0,0),P113L3381S0O0.box),((113,3392,0,0),P113L3392S0O0.box),((113,3404,4,0),P113L3404S4O0.box),((113,3404,6,0),P113L3404S6O0.box),((113,3406,2,0),P113L3406S2O0.box),((113,3431,1,0),P113L3431S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L3064S6O0 : source (113,3064,6,0) = some P113L3064S6O0.box := by decide +kernel
theorem sourceP113L3064S7O0 : source (113,3064,7,0) = some P113L3064S7O0.box := by decide +kernel
theorem sourceP113L3064S8O0 : source (113,3064,8,0) = some P113L3064S8O0.box := by decide +kernel
theorem sourceP113L3064S9O0 : source (113,3064,9,0) = some P113L3064S9O0.box := by decide +kernel
theorem sourceP113L3168S2O0 : source (113,3168,2,0) = some P113L3168S2O0.box := by decide +kernel
theorem sourceP113L3168S3O0 : source (113,3168,3,0) = some P113L3168S3O0.box := by decide +kernel
theorem sourceP113L3170S0O0 : source (113,3170,0,0) = some P113L3170S0O0.box := by decide +kernel
theorem sourceP113L3317S0O0 : source (113,3317,0,0) = some P113L3317S0O0.box := by decide +kernel
theorem sourceP113L3347S0O0 : source (113,3347,0,0) = some P113L3347S0O0.box := by decide +kernel
theorem sourceP113L3379S3O0 : source (113,3379,3,0) = some P113L3379S3O0.box := by decide +kernel
theorem sourceP113L3381S0O0 : source (113,3381,0,0) = some P113L3381S0O0.box := by decide +kernel
theorem sourceP113L3392S0O0 : source (113,3392,0,0) = some P113L3392S0O0.box := by decide +kernel
theorem sourceP113L3404S4O0 : source (113,3404,4,0) = some P113L3404S4O0.box := by decide +kernel
theorem sourceP113L3404S6O0 : source (113,3404,6,0) = some P113L3404S6O0.box := by decide +kernel
theorem sourceP113L3406S2O0 : source (113,3406,2,0) = some P113L3406S2O0.box := by decide +kernel
theorem sourceP113L3431S1O0 : source (113,3431,1,0) = some P113L3431S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,3064,6,0) ∨ k = (113,3064,7,0) ∨ k = (113,3064,8,0) ∨ k = (113,3064,9,0) ∨ k = (113,3168,2,0) ∨ k = (113,3168,3,0) ∨ k = (113,3170,0,0) ∨ k = (113,3317,0,0) ∨ k = (113,3347,0,0) ∨ k = (113,3379,3,0) ∨ k = (113,3381,0,0) ∨ k = (113,3392,0,0) ∨ k = (113,3404,4,0) ∨ k = (113,3404,6,0) ∨ k = (113,3406,2,0) ∨ k = (113,3431,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L3064S6O0.box = b := Option.some.inj (sourceP113L3064S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0029.rowP113L3064S6O0 p w inside
  · subst k
    have same : P113L3064S7O0.box = b := Option.some.inj (sourceP113L3064S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0029.rowP113L3064S7O0 p w inside
  · subst k
    have same : P113L3064S8O0.box = b := Option.some.inj (sourceP113L3064S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0029.rowP113L3064S8O0 p w inside
  · subst k
    have same : P113L3064S9O0.box = b := Option.some.inj (sourceP113L3064S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0029.rowP113L3064S9O0 p w inside
  · subst k
    have same : P113L3168S2O0.box = b := Option.some.inj (sourceP113L3168S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0029.rowP113L3168S2O0 p w inside
  · subst k
    have same : P113L3168S3O0.box = b := Option.some.inj (sourceP113L3168S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0029.rowP113L3168S3O0 p w inside
  · subst k
    have same : P113L3170S0O0.box = b := Option.some.inj (sourceP113L3170S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0029.rowP113L3170S0O0 p w inside
  · subst k
    have same : P113L3317S0O0.box = b := Option.some.inj (sourceP113L3317S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0029.rowP113L3317S0O0 p w inside
  · subst k
    have same : P113L3347S0O0.box = b := Option.some.inj (sourceP113L3347S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0029.rowP113L3347S0O0 p w inside
  · subst k
    have same : P113L3379S3O0.box = b := Option.some.inj (sourceP113L3379S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0029.rowP113L3379S3O0 p w inside
  · subst k
    have same : P113L3381S0O0.box = b := Option.some.inj (sourceP113L3381S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0029.rowP113L3381S0O0 p w inside
  · subst k
    have same : P113L3392S0O0.box = b := Option.some.inj (sourceP113L3392S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0029.rowP113L3392S0O0 p w inside
  · subst k
    have same : P113L3404S4O0.box = b := Option.some.inj (sourceP113L3404S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0029.rowP113L3404S4O0 p w inside
  · subst k
    have same : P113L3404S6O0.box = b := Option.some.inj (sourceP113L3404S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0029.rowP113L3404S6O0 p w inside
  · subst k
    have same : P113L3406S2O0.box = b := Option.some.inj (sourceP113L3406S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0029.rowP113L3406S2O0 p w inside
  · subst k
    have same : P113L3431S1O0.box = b := Option.some.inj (sourceP113L3431S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0029.rowP113L3431S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0029
