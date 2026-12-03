import Cloud.Route.Crop.AppliedLinksPart0527Block0011
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,656,10,0),P527L656S10O0.box),((527,668,0,0),P527L668S0O0.box),((527,668,1,0),P527L668S1O0.box),((527,668,2,0),P527L668S2O0.box),((527,668,3,0),P527L668S3O0.box),((527,668,4,0),P527L668S4O0.box),((527,668,5,0),P527L668S5O0.box),((527,668,6,0),P527L668S6O0.box),((527,682,0,0),P527L682S0O0.box),((527,682,1,0),P527L682S1O0.box),((527,682,2,0),P527L682S2O0.box),((527,682,3,0),P527L682S3O0.box),((527,682,4,0),P527L682S4O0.box),((527,815,0,0),P527L815S0O0.box),((527,815,1,0),P527L815S1O0.box),((527,829,0,0),P527L829S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L656S10O0 : source (527,656,10,0) = some P527L656S10O0.box := by decide +kernel
theorem sourceP527L668S0O0 : source (527,668,0,0) = some P527L668S0O0.box := by decide +kernel
theorem sourceP527L668S1O0 : source (527,668,1,0) = some P527L668S1O0.box := by decide +kernel
theorem sourceP527L668S2O0 : source (527,668,2,0) = some P527L668S2O0.box := by decide +kernel
theorem sourceP527L668S3O0 : source (527,668,3,0) = some P527L668S3O0.box := by decide +kernel
theorem sourceP527L668S4O0 : source (527,668,4,0) = some P527L668S4O0.box := by decide +kernel
theorem sourceP527L668S5O0 : source (527,668,5,0) = some P527L668S5O0.box := by decide +kernel
theorem sourceP527L668S6O0 : source (527,668,6,0) = some P527L668S6O0.box := by decide +kernel
theorem sourceP527L682S0O0 : source (527,682,0,0) = some P527L682S0O0.box := by decide +kernel
theorem sourceP527L682S1O0 : source (527,682,1,0) = some P527L682S1O0.box := by decide +kernel
theorem sourceP527L682S2O0 : source (527,682,2,0) = some P527L682S2O0.box := by decide +kernel
theorem sourceP527L682S3O0 : source (527,682,3,0) = some P527L682S3O0.box := by decide +kernel
theorem sourceP527L682S4O0 : source (527,682,4,0) = some P527L682S4O0.box := by decide +kernel
theorem sourceP527L815S0O0 : source (527,815,0,0) = some P527L815S0O0.box := by decide +kernel
theorem sourceP527L815S1O0 : source (527,815,1,0) = some P527L815S1O0.box := by decide +kernel
theorem sourceP527L829S0O0 : source (527,829,0,0) = some P527L829S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,656,10,0) ∨ k = (527,668,0,0) ∨ k = (527,668,1,0) ∨ k = (527,668,2,0) ∨ k = (527,668,3,0) ∨ k = (527,668,4,0) ∨ k = (527,668,5,0) ∨ k = (527,668,6,0) ∨ k = (527,682,0,0) ∨ k = (527,682,1,0) ∨ k = (527,682,2,0) ∨ k = (527,682,3,0) ∨ k = (527,682,4,0) ∨ k = (527,815,0,0) ∨ k = (527,815,1,0) ∨ k = (527,829,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L656S10O0.box = b := Option.some.inj (sourceP527L656S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0011.rowP527L656S10O0 p w inside
  · subst k
    have same : P527L668S0O0.box = b := Option.some.inj (sourceP527L668S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0011.rowP527L668S0O0 p w inside
  · subst k
    have same : P527L668S1O0.box = b := Option.some.inj (sourceP527L668S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0011.rowP527L668S1O0 p w inside
  · subst k
    have same : P527L668S2O0.box = b := Option.some.inj (sourceP527L668S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0011.rowP527L668S2O0 p w inside
  · subst k
    have same : P527L668S3O0.box = b := Option.some.inj (sourceP527L668S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0011.rowP527L668S3O0 p w inside
  · subst k
    have same : P527L668S4O0.box = b := Option.some.inj (sourceP527L668S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0011.rowP527L668S4O0 p w inside
  · subst k
    have same : P527L668S5O0.box = b := Option.some.inj (sourceP527L668S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0011.rowP527L668S5O0 p w inside
  · subst k
    have same : P527L668S6O0.box = b := Option.some.inj (sourceP527L668S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0011.rowP527L668S6O0 p w inside
  · subst k
    have same : P527L682S0O0.box = b := Option.some.inj (sourceP527L682S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0011.rowP527L682S0O0 p w inside
  · subst k
    have same : P527L682S1O0.box = b := Option.some.inj (sourceP527L682S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0011.rowP527L682S1O0 p w inside
  · subst k
    have same : P527L682S2O0.box = b := Option.some.inj (sourceP527L682S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0011.rowP527L682S2O0 p w inside
  · subst k
    have same : P527L682S3O0.box = b := Option.some.inj (sourceP527L682S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0011.rowP527L682S3O0 p w inside
  · subst k
    have same : P527L682S4O0.box = b := Option.some.inj (sourceP527L682S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0011.rowP527L682S4O0 p w inside
  · subst k
    have same : P527L815S0O0.box = b := Option.some.inj (sourceP527L815S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0011.rowP527L815S0O0 p w inside
  · subst k
    have same : P527L815S1O0.box = b := Option.some.inj (sourceP527L815S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0011.rowP527L815S1O0 p w inside
  · subst k
    have same : P527L829S0O0.box = b := Option.some.inj (sourceP527L829S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0011.rowP527L829S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0011
