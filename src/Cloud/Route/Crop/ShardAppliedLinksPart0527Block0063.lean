import Cloud.Route.Crop.AppliedLinksPart0527Block0063
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0063
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,5937,2,0),P527L5937S2O0.box),((527,5950,0,0),P527L5950S0O0.box),((527,5950,1,0),P527L5950S1O0.box),((527,5950,2,0),P527L5950S2O0.box),((527,5950,3,0),P527L5950S3O0.box),((527,5970,0,0),P527L5970S0O0.box),((527,5970,1,0),P527L5970S1O0.box),((527,5970,2,0),P527L5970S2O0.box),((527,5970,3,0),P527L5970S3O0.box),((527,5971,0,0),P527L5971S0O0.box),((527,5976,0,0),P527L5976S0O0.box),((527,5990,0,0),P527L5990S0O0.box),((527,6060,0,0),P527L6060S0O0.box),((527,6060,1,0),P527L6060S1O0.box),((527,6060,2,0),P527L6060S2O0.box),((527,6060,3,0),P527L6060S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L5937S2O0 : source (527,5937,2,0) = some P527L5937S2O0.box := by decide +kernel
theorem sourceP527L5950S0O0 : source (527,5950,0,0) = some P527L5950S0O0.box := by decide +kernel
theorem sourceP527L5950S1O0 : source (527,5950,1,0) = some P527L5950S1O0.box := by decide +kernel
theorem sourceP527L5950S2O0 : source (527,5950,2,0) = some P527L5950S2O0.box := by decide +kernel
theorem sourceP527L5950S3O0 : source (527,5950,3,0) = some P527L5950S3O0.box := by decide +kernel
theorem sourceP527L5970S0O0 : source (527,5970,0,0) = some P527L5970S0O0.box := by decide +kernel
theorem sourceP527L5970S1O0 : source (527,5970,1,0) = some P527L5970S1O0.box := by decide +kernel
theorem sourceP527L5970S2O0 : source (527,5970,2,0) = some P527L5970S2O0.box := by decide +kernel
theorem sourceP527L5970S3O0 : source (527,5970,3,0) = some P527L5970S3O0.box := by decide +kernel
theorem sourceP527L5971S0O0 : source (527,5971,0,0) = some P527L5971S0O0.box := by decide +kernel
theorem sourceP527L5976S0O0 : source (527,5976,0,0) = some P527L5976S0O0.box := by decide +kernel
theorem sourceP527L5990S0O0 : source (527,5990,0,0) = some P527L5990S0O0.box := by decide +kernel
theorem sourceP527L6060S0O0 : source (527,6060,0,0) = some P527L6060S0O0.box := by decide +kernel
theorem sourceP527L6060S1O0 : source (527,6060,1,0) = some P527L6060S1O0.box := by decide +kernel
theorem sourceP527L6060S2O0 : source (527,6060,2,0) = some P527L6060S2O0.box := by decide +kernel
theorem sourceP527L6060S3O0 : source (527,6060,3,0) = some P527L6060S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,5937,2,0) ∨ k = (527,5950,0,0) ∨ k = (527,5950,1,0) ∨ k = (527,5950,2,0) ∨ k = (527,5950,3,0) ∨ k = (527,5970,0,0) ∨ k = (527,5970,1,0) ∨ k = (527,5970,2,0) ∨ k = (527,5970,3,0) ∨ k = (527,5971,0,0) ∨ k = (527,5976,0,0) ∨ k = (527,5990,0,0) ∨ k = (527,6060,0,0) ∨ k = (527,6060,1,0) ∨ k = (527,6060,2,0) ∨ k = (527,6060,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L5937S2O0.box = b := Option.some.inj (sourceP527L5937S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0063.rowP527L5937S2O0 p w inside
  · subst k
    have same : P527L5950S0O0.box = b := Option.some.inj (sourceP527L5950S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0063.rowP527L5950S0O0 p w inside
  · subst k
    have same : P527L5950S1O0.box = b := Option.some.inj (sourceP527L5950S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0063.rowP527L5950S1O0 p w inside
  · subst k
    have same : P527L5950S2O0.box = b := Option.some.inj (sourceP527L5950S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0063.rowP527L5950S2O0 p w inside
  · subst k
    have same : P527L5950S3O0.box = b := Option.some.inj (sourceP527L5950S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0063.rowP527L5950S3O0 p w inside
  · subst k
    have same : P527L5970S0O0.box = b := Option.some.inj (sourceP527L5970S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0063.rowP527L5970S0O0 p w inside
  · subst k
    have same : P527L5970S1O0.box = b := Option.some.inj (sourceP527L5970S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0063.rowP527L5970S1O0 p w inside
  · subst k
    have same : P527L5970S2O0.box = b := Option.some.inj (sourceP527L5970S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0063.rowP527L5970S2O0 p w inside
  · subst k
    have same : P527L5970S3O0.box = b := Option.some.inj (sourceP527L5970S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0063.rowP527L5970S3O0 p w inside
  · subst k
    have same : P527L5971S0O0.box = b := Option.some.inj (sourceP527L5971S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0063.rowP527L5971S0O0 p w inside
  · subst k
    have same : P527L5976S0O0.box = b := Option.some.inj (sourceP527L5976S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0063.rowP527L5976S0O0 p w inside
  · subst k
    have same : P527L5990S0O0.box = b := Option.some.inj (sourceP527L5990S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0063.rowP527L5990S0O0 p w inside
  · subst k
    have same : P527L6060S0O0.box = b := Option.some.inj (sourceP527L6060S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0063.rowP527L6060S0O0 p w inside
  · subst k
    have same : P527L6060S1O0.box = b := Option.some.inj (sourceP527L6060S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0063.rowP527L6060S1O0 p w inside
  · subst k
    have same : P527L6060S2O0.box = b := Option.some.inj (sourceP527L6060S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0063.rowP527L6060S2O0 p w inside
  · subst k
    have same : P527L6060S3O0.box = b := Option.some.inj (sourceP527L6060S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0063.rowP527L6060S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0063
