import Cloud.Route.Crop.AppliedLinksPart0113Block0012
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,1132,0,0),P113L1132S0O0.box),((113,1132,5,0),P113L1132S5O0.box),((113,1133,0,0),P113L1133S0O0.box),((113,1133,4,0),P113L1133S4O0.box),((113,1133,5,0),P113L1133S5O0.box),((113,1133,6,0),P113L1133S6O0.box),((113,1142,0,0),P113L1142S0O0.box),((113,1142,1,0),P113L1142S1O0.box),((113,1150,2,0),P113L1150S2O0.box),((113,1150,3,0),P113L1150S3O0.box),((113,1151,6,0),P113L1151S6O0.box),((113,1151,10,0),P113L1151S10O0.box),((113,1152,1,0),P113L1152S1O0.box),((113,1157,1,0),P113L1157S1O0.box),((113,1157,2,0),P113L1157S2O0.box),((113,1157,3,0),P113L1157S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L1132S0O0 : source (113,1132,0,0) = some P113L1132S0O0.box := by decide +kernel
theorem sourceP113L1132S5O0 : source (113,1132,5,0) = some P113L1132S5O0.box := by decide +kernel
theorem sourceP113L1133S0O0 : source (113,1133,0,0) = some P113L1133S0O0.box := by decide +kernel
theorem sourceP113L1133S4O0 : source (113,1133,4,0) = some P113L1133S4O0.box := by decide +kernel
theorem sourceP113L1133S5O0 : source (113,1133,5,0) = some P113L1133S5O0.box := by decide +kernel
theorem sourceP113L1133S6O0 : source (113,1133,6,0) = some P113L1133S6O0.box := by decide +kernel
theorem sourceP113L1142S0O0 : source (113,1142,0,0) = some P113L1142S0O0.box := by decide +kernel
theorem sourceP113L1142S1O0 : source (113,1142,1,0) = some P113L1142S1O0.box := by decide +kernel
theorem sourceP113L1150S2O0 : source (113,1150,2,0) = some P113L1150S2O0.box := by decide +kernel
theorem sourceP113L1150S3O0 : source (113,1150,3,0) = some P113L1150S3O0.box := by decide +kernel
theorem sourceP113L1151S6O0 : source (113,1151,6,0) = some P113L1151S6O0.box := by decide +kernel
theorem sourceP113L1151S10O0 : source (113,1151,10,0) = some P113L1151S10O0.box := by decide +kernel
theorem sourceP113L1152S1O0 : source (113,1152,1,0) = some P113L1152S1O0.box := by decide +kernel
theorem sourceP113L1157S1O0 : source (113,1157,1,0) = some P113L1157S1O0.box := by decide +kernel
theorem sourceP113L1157S2O0 : source (113,1157,2,0) = some P113L1157S2O0.box := by decide +kernel
theorem sourceP113L1157S3O0 : source (113,1157,3,0) = some P113L1157S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,1132,0,0) ∨ k = (113,1132,5,0) ∨ k = (113,1133,0,0) ∨ k = (113,1133,4,0) ∨ k = (113,1133,5,0) ∨ k = (113,1133,6,0) ∨ k = (113,1142,0,0) ∨ k = (113,1142,1,0) ∨ k = (113,1150,2,0) ∨ k = (113,1150,3,0) ∨ k = (113,1151,6,0) ∨ k = (113,1151,10,0) ∨ k = (113,1152,1,0) ∨ k = (113,1157,1,0) ∨ k = (113,1157,2,0) ∨ k = (113,1157,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L1132S0O0.box = b := Option.some.inj (sourceP113L1132S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0012.rowP113L1132S0O0 p w inside
  · subst k
    have same : P113L1132S5O0.box = b := Option.some.inj (sourceP113L1132S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0012.rowP113L1132S5O0 p w inside
  · subst k
    have same : P113L1133S0O0.box = b := Option.some.inj (sourceP113L1133S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0012.rowP113L1133S0O0 p w inside
  · subst k
    have same : P113L1133S4O0.box = b := Option.some.inj (sourceP113L1133S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0012.rowP113L1133S4O0 p w inside
  · subst k
    have same : P113L1133S5O0.box = b := Option.some.inj (sourceP113L1133S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0012.rowP113L1133S5O0 p w inside
  · subst k
    have same : P113L1133S6O0.box = b := Option.some.inj (sourceP113L1133S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0012.rowP113L1133S6O0 p w inside
  · subst k
    have same : P113L1142S0O0.box = b := Option.some.inj (sourceP113L1142S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0012.rowP113L1142S0O0 p w inside
  · subst k
    have same : P113L1142S1O0.box = b := Option.some.inj (sourceP113L1142S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0012.rowP113L1142S1O0 p w inside
  · subst k
    have same : P113L1150S2O0.box = b := Option.some.inj (sourceP113L1150S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0012.rowP113L1150S2O0 p w inside
  · subst k
    have same : P113L1150S3O0.box = b := Option.some.inj (sourceP113L1150S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0012.rowP113L1150S3O0 p w inside
  · subst k
    have same : P113L1151S6O0.box = b := Option.some.inj (sourceP113L1151S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0012.rowP113L1151S6O0 p w inside
  · subst k
    have same : P113L1151S10O0.box = b := Option.some.inj (sourceP113L1151S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0012.rowP113L1151S10O0 p w inside
  · subst k
    have same : P113L1152S1O0.box = b := Option.some.inj (sourceP113L1152S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0012.rowP113L1152S1O0 p w inside
  · subst k
    have same : P113L1157S1O0.box = b := Option.some.inj (sourceP113L1157S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0012.rowP113L1157S1O0 p w inside
  · subst k
    have same : P113L1157S2O0.box = b := Option.some.inj (sourceP113L1157S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0012.rowP113L1157S2O0 p w inside
  · subst k
    have same : P113L1157S3O0.box = b := Option.some.inj (sourceP113L1157S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0012.rowP113L1157S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0012
