import Cloud.Route.Crop.AppliedLinksPart0768Block0251
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0251
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,34481,1,0),P768L34481S1O0.box),((768,34495,0,0),P768L34495S0O0.box),((768,34495,3,0),P768L34495S3O0.box),((768,34495,4,0),P768L34495S4O0.box),((768,34501,3,0),P768L34501S3O0.box),((768,34504,3,0),P768L34504S3O0.box),((768,34508,1,0),P768L34508S1O0.box),((768,34519,3,0),P768L34519S3O0.box),((768,34520,4,0),P768L34520S4O0.box),((768,34520,5,0),P768L34520S5O0.box),((768,34520,8,0),P768L34520S8O0.box),((768,34547,1,0),P768L34547S1O0.box),((768,34547,4,0),P768L34547S4O0.box),((768,34547,5,0),P768L34547S5O0.box),((768,34548,2,0),P768L34548S2O0.box),((768,34548,3,0),P768L34548S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L34481S1O0 : source (768,34481,1,0) = some P768L34481S1O0.box := by decide +kernel
theorem sourceP768L34495S0O0 : source (768,34495,0,0) = some P768L34495S0O0.box := by decide +kernel
theorem sourceP768L34495S3O0 : source (768,34495,3,0) = some P768L34495S3O0.box := by decide +kernel
theorem sourceP768L34495S4O0 : source (768,34495,4,0) = some P768L34495S4O0.box := by decide +kernel
theorem sourceP768L34501S3O0 : source (768,34501,3,0) = some P768L34501S3O0.box := by decide +kernel
theorem sourceP768L34504S3O0 : source (768,34504,3,0) = some P768L34504S3O0.box := by decide +kernel
theorem sourceP768L34508S1O0 : source (768,34508,1,0) = some P768L34508S1O0.box := by decide +kernel
theorem sourceP768L34519S3O0 : source (768,34519,3,0) = some P768L34519S3O0.box := by decide +kernel
theorem sourceP768L34520S4O0 : source (768,34520,4,0) = some P768L34520S4O0.box := by decide +kernel
theorem sourceP768L34520S5O0 : source (768,34520,5,0) = some P768L34520S5O0.box := by decide +kernel
theorem sourceP768L34520S8O0 : source (768,34520,8,0) = some P768L34520S8O0.box := by decide +kernel
theorem sourceP768L34547S1O0 : source (768,34547,1,0) = some P768L34547S1O0.box := by decide +kernel
theorem sourceP768L34547S4O0 : source (768,34547,4,0) = some P768L34547S4O0.box := by decide +kernel
theorem sourceP768L34547S5O0 : source (768,34547,5,0) = some P768L34547S5O0.box := by decide +kernel
theorem sourceP768L34548S2O0 : source (768,34548,2,0) = some P768L34548S2O0.box := by decide +kernel
theorem sourceP768L34548S3O0 : source (768,34548,3,0) = some P768L34548S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,34481,1,0) ∨ k = (768,34495,0,0) ∨ k = (768,34495,3,0) ∨ k = (768,34495,4,0) ∨ k = (768,34501,3,0) ∨ k = (768,34504,3,0) ∨ k = (768,34508,1,0) ∨ k = (768,34519,3,0) ∨ k = (768,34520,4,0) ∨ k = (768,34520,5,0) ∨ k = (768,34520,8,0) ∨ k = (768,34547,1,0) ∨ k = (768,34547,4,0) ∨ k = (768,34547,5,0) ∨ k = (768,34548,2,0) ∨ k = (768,34548,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L34481S1O0.box = b := Option.some.inj (sourceP768L34481S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0251.rowP768L34481S1O0 p w inside
  · subst k
    have same : P768L34495S0O0.box = b := Option.some.inj (sourceP768L34495S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0251.rowP768L34495S0O0 p w inside
  · subst k
    have same : P768L34495S3O0.box = b := Option.some.inj (sourceP768L34495S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0251.rowP768L34495S3O0 p w inside
  · subst k
    have same : P768L34495S4O0.box = b := Option.some.inj (sourceP768L34495S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0251.rowP768L34495S4O0 p w inside
  · subst k
    have same : P768L34501S3O0.box = b := Option.some.inj (sourceP768L34501S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0251.rowP768L34501S3O0 p w inside
  · subst k
    have same : P768L34504S3O0.box = b := Option.some.inj (sourceP768L34504S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0251.rowP768L34504S3O0 p w inside
  · subst k
    have same : P768L34508S1O0.box = b := Option.some.inj (sourceP768L34508S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0251.rowP768L34508S1O0 p w inside
  · subst k
    have same : P768L34519S3O0.box = b := Option.some.inj (sourceP768L34519S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0251.rowP768L34519S3O0 p w inside
  · subst k
    have same : P768L34520S4O0.box = b := Option.some.inj (sourceP768L34520S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0251.rowP768L34520S4O0 p w inside
  · subst k
    have same : P768L34520S5O0.box = b := Option.some.inj (sourceP768L34520S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0251.rowP768L34520S5O0 p w inside
  · subst k
    have same : P768L34520S8O0.box = b := Option.some.inj (sourceP768L34520S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0251.rowP768L34520S8O0 p w inside
  · subst k
    have same : P768L34547S1O0.box = b := Option.some.inj (sourceP768L34547S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0251.rowP768L34547S1O0 p w inside
  · subst k
    have same : P768L34547S4O0.box = b := Option.some.inj (sourceP768L34547S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0251.rowP768L34547S4O0 p w inside
  · subst k
    have same : P768L34547S5O0.box = b := Option.some.inj (sourceP768L34547S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0251.rowP768L34547S5O0 p w inside
  · subst k
    have same : P768L34548S2O0.box = b := Option.some.inj (sourceP768L34548S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0251.rowP768L34548S2O0 p w inside
  · subst k
    have same : P768L34548S3O0.box = b := Option.some.inj (sourceP768L34548S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0251.rowP768L34548S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0251
