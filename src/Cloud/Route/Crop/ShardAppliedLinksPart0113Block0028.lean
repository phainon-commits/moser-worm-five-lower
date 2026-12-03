import Cloud.Route.Crop.AppliedLinksPart0113Block0028
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0028
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,2965,2,0),P113L2965S2O0.box),((113,2971,0,0),P113L2971S0O0.box),((113,2971,1,0),P113L2971S1O0.box),((113,2971,2,0),P113L2971S2O0.box),((113,2980,0,0),P113L2980S0O0.box),((113,2980,1,0),P113L2980S1O0.box),((113,2980,2,0),P113L2980S2O0.box),((113,2980,3,0),P113L2980S3O0.box),((113,3009,1,0),P113L3009S1O0.box),((113,3011,1,0),P113L3011S1O0.box),((113,3027,0,0),P113L3027S0O0.box),((113,3064,1,0),P113L3064S1O0.box),((113,3064,2,0),P113L3064S2O0.box),((113,3064,3,0),P113L3064S3O0.box),((113,3064,4,0),P113L3064S4O0.box),((113,3064,5,0),P113L3064S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L2965S2O0 : source (113,2965,2,0) = some P113L2965S2O0.box := by decide +kernel
theorem sourceP113L2971S0O0 : source (113,2971,0,0) = some P113L2971S0O0.box := by decide +kernel
theorem sourceP113L2971S1O0 : source (113,2971,1,0) = some P113L2971S1O0.box := by decide +kernel
theorem sourceP113L2971S2O0 : source (113,2971,2,0) = some P113L2971S2O0.box := by decide +kernel
theorem sourceP113L2980S0O0 : source (113,2980,0,0) = some P113L2980S0O0.box := by decide +kernel
theorem sourceP113L2980S1O0 : source (113,2980,1,0) = some P113L2980S1O0.box := by decide +kernel
theorem sourceP113L2980S2O0 : source (113,2980,2,0) = some P113L2980S2O0.box := by decide +kernel
theorem sourceP113L2980S3O0 : source (113,2980,3,0) = some P113L2980S3O0.box := by decide +kernel
theorem sourceP113L3009S1O0 : source (113,3009,1,0) = some P113L3009S1O0.box := by decide +kernel
theorem sourceP113L3011S1O0 : source (113,3011,1,0) = some P113L3011S1O0.box := by decide +kernel
theorem sourceP113L3027S0O0 : source (113,3027,0,0) = some P113L3027S0O0.box := by decide +kernel
theorem sourceP113L3064S1O0 : source (113,3064,1,0) = some P113L3064S1O0.box := by decide +kernel
theorem sourceP113L3064S2O0 : source (113,3064,2,0) = some P113L3064S2O0.box := by decide +kernel
theorem sourceP113L3064S3O0 : source (113,3064,3,0) = some P113L3064S3O0.box := by decide +kernel
theorem sourceP113L3064S4O0 : source (113,3064,4,0) = some P113L3064S4O0.box := by decide +kernel
theorem sourceP113L3064S5O0 : source (113,3064,5,0) = some P113L3064S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,2965,2,0) ∨ k = (113,2971,0,0) ∨ k = (113,2971,1,0) ∨ k = (113,2971,2,0) ∨ k = (113,2980,0,0) ∨ k = (113,2980,1,0) ∨ k = (113,2980,2,0) ∨ k = (113,2980,3,0) ∨ k = (113,3009,1,0) ∨ k = (113,3011,1,0) ∨ k = (113,3027,0,0) ∨ k = (113,3064,1,0) ∨ k = (113,3064,2,0) ∨ k = (113,3064,3,0) ∨ k = (113,3064,4,0) ∨ k = (113,3064,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L2965S2O0.box = b := Option.some.inj (sourceP113L2965S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0028.rowP113L2965S2O0 p w inside
  · subst k
    have same : P113L2971S0O0.box = b := Option.some.inj (sourceP113L2971S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0028.rowP113L2971S0O0 p w inside
  · subst k
    have same : P113L2971S1O0.box = b := Option.some.inj (sourceP113L2971S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0028.rowP113L2971S1O0 p w inside
  · subst k
    have same : P113L2971S2O0.box = b := Option.some.inj (sourceP113L2971S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0028.rowP113L2971S2O0 p w inside
  · subst k
    have same : P113L2980S0O0.box = b := Option.some.inj (sourceP113L2980S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0028.rowP113L2980S0O0 p w inside
  · subst k
    have same : P113L2980S1O0.box = b := Option.some.inj (sourceP113L2980S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0028.rowP113L2980S1O0 p w inside
  · subst k
    have same : P113L2980S2O0.box = b := Option.some.inj (sourceP113L2980S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0028.rowP113L2980S2O0 p w inside
  · subst k
    have same : P113L2980S3O0.box = b := Option.some.inj (sourceP113L2980S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0028.rowP113L2980S3O0 p w inside
  · subst k
    have same : P113L3009S1O0.box = b := Option.some.inj (sourceP113L3009S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0028.rowP113L3009S1O0 p w inside
  · subst k
    have same : P113L3011S1O0.box = b := Option.some.inj (sourceP113L3011S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0028.rowP113L3011S1O0 p w inside
  · subst k
    have same : P113L3027S0O0.box = b := Option.some.inj (sourceP113L3027S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0028.rowP113L3027S0O0 p w inside
  · subst k
    have same : P113L3064S1O0.box = b := Option.some.inj (sourceP113L3064S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0028.rowP113L3064S1O0 p w inside
  · subst k
    have same : P113L3064S2O0.box = b := Option.some.inj (sourceP113L3064S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0028.rowP113L3064S2O0 p w inside
  · subst k
    have same : P113L3064S3O0.box = b := Option.some.inj (sourceP113L3064S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0028.rowP113L3064S3O0 p w inside
  · subst k
    have same : P113L3064S4O0.box = b := Option.some.inj (sourceP113L3064S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0028.rowP113L3064S4O0 p w inside
  · subst k
    have same : P113L3064S5O0.box = b := Option.some.inj (sourceP113L3064S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0028.rowP113L3064S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0028
