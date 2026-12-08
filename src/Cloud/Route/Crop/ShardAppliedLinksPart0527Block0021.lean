import Cloud.Route.Crop.AppliedLinksPart0527Block0021
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0021
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,2253,0,0),P527L2253S0O0.box),((527,2260,0,0),P527L2260S0O0.box),((527,2260,1,0),P527L2260S1O0.box),((527,2260,2,0),P527L2260S2O0.box),((527,2260,3,0),P527L2260S3O0.box),((527,2260,4,0),P527L2260S4O0.box),((527,2260,5,0),P527L2260S5O0.box),((527,2260,6,0),P527L2260S6O0.box),((527,2260,7,0),P527L2260S7O0.box),((527,2260,8,0),P527L2260S8O0.box),((527,2263,6,0),P527L2263S6O0.box),((527,2263,10,0),P527L2263S10O0.box),((527,2263,11,0),P527L2263S11O0.box),((527,2270,0,0),P527L2270S0O0.box),((527,2270,1,0),P527L2270S1O0.box),((527,2270,4,0),P527L2270S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L2253S0O0 : source (527,2253,0,0) = some P527L2253S0O0.box := by decide +kernel
theorem sourceP527L2260S0O0 : source (527,2260,0,0) = some P527L2260S0O0.box := by decide +kernel
theorem sourceP527L2260S1O0 : source (527,2260,1,0) = some P527L2260S1O0.box := by decide +kernel
theorem sourceP527L2260S2O0 : source (527,2260,2,0) = some P527L2260S2O0.box := by decide +kernel
theorem sourceP527L2260S3O0 : source (527,2260,3,0) = some P527L2260S3O0.box := by decide +kernel
theorem sourceP527L2260S4O0 : source (527,2260,4,0) = some P527L2260S4O0.box := by decide +kernel
theorem sourceP527L2260S5O0 : source (527,2260,5,0) = some P527L2260S5O0.box := by decide +kernel
theorem sourceP527L2260S6O0 : source (527,2260,6,0) = some P527L2260S6O0.box := by decide +kernel
theorem sourceP527L2260S7O0 : source (527,2260,7,0) = some P527L2260S7O0.box := by decide +kernel
theorem sourceP527L2260S8O0 : source (527,2260,8,0) = some P527L2260S8O0.box := by decide +kernel
theorem sourceP527L2263S6O0 : source (527,2263,6,0) = some P527L2263S6O0.box := by decide +kernel
theorem sourceP527L2263S10O0 : source (527,2263,10,0) = some P527L2263S10O0.box := by decide +kernel
theorem sourceP527L2263S11O0 : source (527,2263,11,0) = some P527L2263S11O0.box := by decide +kernel
theorem sourceP527L2270S0O0 : source (527,2270,0,0) = some P527L2270S0O0.box := by decide +kernel
theorem sourceP527L2270S1O0 : source (527,2270,1,0) = some P527L2270S1O0.box := by decide +kernel
theorem sourceP527L2270S4O0 : source (527,2270,4,0) = some P527L2270S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,2253,0,0) ∨ k = (527,2260,0,0) ∨ k = (527,2260,1,0) ∨ k = (527,2260,2,0) ∨ k = (527,2260,3,0) ∨ k = (527,2260,4,0) ∨ k = (527,2260,5,0) ∨ k = (527,2260,6,0) ∨ k = (527,2260,7,0) ∨ k = (527,2260,8,0) ∨ k = (527,2263,6,0) ∨ k = (527,2263,10,0) ∨ k = (527,2263,11,0) ∨ k = (527,2270,0,0) ∨ k = (527,2270,1,0) ∨ k = (527,2270,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L2253S0O0.box = b := Option.some.inj (sourceP527L2253S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0021.rowP527L2253S0O0 p w inside
  · subst k
    have same : P527L2260S0O0.box = b := Option.some.inj (sourceP527L2260S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0021.rowP527L2260S0O0 p w inside
  · subst k
    have same : P527L2260S1O0.box = b := Option.some.inj (sourceP527L2260S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0021.rowP527L2260S1O0 p w inside
  · subst k
    have same : P527L2260S2O0.box = b := Option.some.inj (sourceP527L2260S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0021.rowP527L2260S2O0 p w inside
  · subst k
    have same : P527L2260S3O0.box = b := Option.some.inj (sourceP527L2260S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0021.rowP527L2260S3O0 p w inside
  · subst k
    have same : P527L2260S4O0.box = b := Option.some.inj (sourceP527L2260S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0021.rowP527L2260S4O0 p w inside
  · subst k
    have same : P527L2260S5O0.box = b := Option.some.inj (sourceP527L2260S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0021.rowP527L2260S5O0 p w inside
  · subst k
    have same : P527L2260S6O0.box = b := Option.some.inj (sourceP527L2260S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0021.rowP527L2260S6O0 p w inside
  · subst k
    have same : P527L2260S7O0.box = b := Option.some.inj (sourceP527L2260S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0021.rowP527L2260S7O0 p w inside
  · subst k
    have same : P527L2260S8O0.box = b := Option.some.inj (sourceP527L2260S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0021.rowP527L2260S8O0 p w inside
  · subst k
    have same : P527L2263S6O0.box = b := Option.some.inj (sourceP527L2263S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0021.rowP527L2263S6O0 p w inside
  · subst k
    have same : P527L2263S10O0.box = b := Option.some.inj (sourceP527L2263S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0021.rowP527L2263S10O0 p w inside
  · subst k
    have same : P527L2263S11O0.box = b := Option.some.inj (sourceP527L2263S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0021.rowP527L2263S11O0 p w inside
  · subst k
    have same : P527L2270S0O0.box = b := Option.some.inj (sourceP527L2270S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0021.rowP527L2270S0O0 p w inside
  · subst k
    have same : P527L2270S1O0.box = b := Option.some.inj (sourceP527L2270S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0021.rowP527L2270S1O0 p w inside
  · subst k
    have same : P527L2270S4O0.box = b := Option.some.inj (sourceP527L2270S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0021.rowP527L2270S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0021
