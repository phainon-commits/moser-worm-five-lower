import Cloud.Route.Crop.AppliedLinksPart0577Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((577,354,8,0),P577L354S8O0.box),((577,354,10,0),P577L354S10O0.box),((577,356,7,0),P577L356S7O0.box),((577,356,8,0),P577L356S8O0.box),((577,356,9,0),P577L356S9O0.box),((577,387,3,0),P577L387S3O0.box),((577,394,0,0),P577L394S0O0.box),((577,394,3,0),P577L394S3O0.box),((577,396,0,0),P577L396S0O0.box),((577,396,2,0),P577L396S2O0.box),((577,396,3,0),P577L396S3O0.box),((577,397,0,0),P577L397S0O0.box),((577,397,1,0),P577L397S1O0.box),((577,398,3,0),P577L398S3O0.box),((577,398,4,0),P577L398S4O0.box),((577,404,0,0),P577L404S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP577L354S8O0 : source (577,354,8,0) = some P577L354S8O0.box := by decide +kernel
theorem sourceP577L354S10O0 : source (577,354,10,0) = some P577L354S10O0.box := by decide +kernel
theorem sourceP577L356S7O0 : source (577,356,7,0) = some P577L356S7O0.box := by decide +kernel
theorem sourceP577L356S8O0 : source (577,356,8,0) = some P577L356S8O0.box := by decide +kernel
theorem sourceP577L356S9O0 : source (577,356,9,0) = some P577L356S9O0.box := by decide +kernel
theorem sourceP577L387S3O0 : source (577,387,3,0) = some P577L387S3O0.box := by decide +kernel
theorem sourceP577L394S0O0 : source (577,394,0,0) = some P577L394S0O0.box := by decide +kernel
theorem sourceP577L394S3O0 : source (577,394,3,0) = some P577L394S3O0.box := by decide +kernel
theorem sourceP577L396S0O0 : source (577,396,0,0) = some P577L396S0O0.box := by decide +kernel
theorem sourceP577L396S2O0 : source (577,396,2,0) = some P577L396S2O0.box := by decide +kernel
theorem sourceP577L396S3O0 : source (577,396,3,0) = some P577L396S3O0.box := by decide +kernel
theorem sourceP577L397S0O0 : source (577,397,0,0) = some P577L397S0O0.box := by decide +kernel
theorem sourceP577L397S1O0 : source (577,397,1,0) = some P577L397S1O0.box := by decide +kernel
theorem sourceP577L398S3O0 : source (577,398,3,0) = some P577L398S3O0.box := by decide +kernel
theorem sourceP577L398S4O0 : source (577,398,4,0) = some P577L398S4O0.box := by decide +kernel
theorem sourceP577L404S0O0 : source (577,404,0,0) = some P577L404S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (577,354,8,0) ∨ k = (577,354,10,0) ∨ k = (577,356,7,0) ∨ k = (577,356,8,0) ∨ k = (577,356,9,0) ∨ k = (577,387,3,0) ∨ k = (577,394,0,0) ∨ k = (577,394,3,0) ∨ k = (577,396,0,0) ∨ k = (577,396,2,0) ∨ k = (577,396,3,0) ∨ k = (577,397,0,0) ∨ k = (577,397,1,0) ∨ k = (577,398,3,0) ∨ k = (577,398,4,0) ∨ k = (577,404,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0577.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P577L354S8O0.box = b := Option.some.inj (sourceP577L354S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0002.rowP577L354S8O0 p w inside
  · subst k
    have same : P577L354S10O0.box = b := Option.some.inj (sourceP577L354S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0002.rowP577L354S10O0 p w inside
  · subst k
    have same : P577L356S7O0.box = b := Option.some.inj (sourceP577L356S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0002.rowP577L356S7O0 p w inside
  · subst k
    have same : P577L356S8O0.box = b := Option.some.inj (sourceP577L356S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0002.rowP577L356S8O0 p w inside
  · subst k
    have same : P577L356S9O0.box = b := Option.some.inj (sourceP577L356S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0002.rowP577L356S9O0 p w inside
  · subst k
    have same : P577L387S3O0.box = b := Option.some.inj (sourceP577L387S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0002.rowP577L387S3O0 p w inside
  · subst k
    have same : P577L394S0O0.box = b := Option.some.inj (sourceP577L394S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0002.rowP577L394S0O0 p w inside
  · subst k
    have same : P577L394S3O0.box = b := Option.some.inj (sourceP577L394S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0002.rowP577L394S3O0 p w inside
  · subst k
    have same : P577L396S0O0.box = b := Option.some.inj (sourceP577L396S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0002.rowP577L396S0O0 p w inside
  · subst k
    have same : P577L396S2O0.box = b := Option.some.inj (sourceP577L396S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0002.rowP577L396S2O0 p w inside
  · subst k
    have same : P577L396S3O0.box = b := Option.some.inj (sourceP577L396S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0002.rowP577L396S3O0 p w inside
  · subst k
    have same : P577L397S0O0.box = b := Option.some.inj (sourceP577L397S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0002.rowP577L397S0O0 p w inside
  · subst k
    have same : P577L397S1O0.box = b := Option.some.inj (sourceP577L397S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0002.rowP577L397S1O0 p w inside
  · subst k
    have same : P577L398S3O0.box = b := Option.some.inj (sourceP577L398S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0002.rowP577L398S3O0 p w inside
  · subst k
    have same : P577L398S4O0.box = b := Option.some.inj (sourceP577L398S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0002.rowP577L398S4O0 p w inside
  · subst k
    have same : P577L404S0O0.box = b := Option.some.inj (sourceP577L404S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0002.rowP577L404S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0002
