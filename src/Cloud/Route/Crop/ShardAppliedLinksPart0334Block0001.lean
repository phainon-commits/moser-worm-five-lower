import Cloud.Route.Crop.AppliedLinksPart0334Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0334Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((334,525,11,0),P334L525S11O0.box),((334,545,3,0),P334L545S3O0.box),((334,545,8,0),P334L545S8O0.box),((334,593,0,0),P334L593S0O0.box),((334,632,0,0),P334L632S0O0.box),((334,632,1,0),P334L632S1O0.box),((334,712,0,0),P334L712S0O0.box),((334,712,1,0),P334L712S1O0.box),((334,712,2,0),P334L712S2O0.box),((334,712,3,0),P334L712S3O0.box),((334,718,0,0),P334L718S0O0.box),((334,718,1,0),P334L718S1O0.box),((334,718,3,0),P334L718S3O0.box),((334,766,0,0),P334L766S0O0.box),((334,887,3,0),P334L887S3O0.box),((334,1064,0,0),P334L1064S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP334L525S11O0 : source (334,525,11,0) = some P334L525S11O0.box := by decide +kernel
theorem sourceP334L545S3O0 : source (334,545,3,0) = some P334L545S3O0.box := by decide +kernel
theorem sourceP334L545S8O0 : source (334,545,8,0) = some P334L545S8O0.box := by decide +kernel
theorem sourceP334L593S0O0 : source (334,593,0,0) = some P334L593S0O0.box := by decide +kernel
theorem sourceP334L632S0O0 : source (334,632,0,0) = some P334L632S0O0.box := by decide +kernel
theorem sourceP334L632S1O0 : source (334,632,1,0) = some P334L632S1O0.box := by decide +kernel
theorem sourceP334L712S0O0 : source (334,712,0,0) = some P334L712S0O0.box := by decide +kernel
theorem sourceP334L712S1O0 : source (334,712,1,0) = some P334L712S1O0.box := by decide +kernel
theorem sourceP334L712S2O0 : source (334,712,2,0) = some P334L712S2O0.box := by decide +kernel
theorem sourceP334L712S3O0 : source (334,712,3,0) = some P334L712S3O0.box := by decide +kernel
theorem sourceP334L718S0O0 : source (334,718,0,0) = some P334L718S0O0.box := by decide +kernel
theorem sourceP334L718S1O0 : source (334,718,1,0) = some P334L718S1O0.box := by decide +kernel
theorem sourceP334L718S3O0 : source (334,718,3,0) = some P334L718S3O0.box := by decide +kernel
theorem sourceP334L766S0O0 : source (334,766,0,0) = some P334L766S0O0.box := by decide +kernel
theorem sourceP334L887S3O0 : source (334,887,3,0) = some P334L887S3O0.box := by decide +kernel
theorem sourceP334L1064S0O0 : source (334,1064,0,0) = some P334L1064S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (334,525,11,0) ∨ k = (334,545,3,0) ∨ k = (334,545,8,0) ∨ k = (334,593,0,0) ∨ k = (334,632,0,0) ∨ k = (334,632,1,0) ∨ k = (334,712,0,0) ∨ k = (334,712,1,0) ∨ k = (334,712,2,0) ∨ k = (334,712,3,0) ∨ k = (334,718,0,0) ∨ k = (334,718,1,0) ∨ k = (334,718,3,0) ∨ k = (334,766,0,0) ∨ k = (334,887,3,0) ∨ k = (334,1064,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0334.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P334L525S11O0.box = b := Option.some.inj (sourceP334L525S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0001.rowP334L525S11O0 p w inside
  · subst k
    have same : P334L545S3O0.box = b := Option.some.inj (sourceP334L545S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0001.rowP334L545S3O0 p w inside
  · subst k
    have same : P334L545S8O0.box = b := Option.some.inj (sourceP334L545S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0001.rowP334L545S8O0 p w inside
  · subst k
    have same : P334L593S0O0.box = b := Option.some.inj (sourceP334L593S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0001.rowP334L593S0O0 p w inside
  · subst k
    have same : P334L632S0O0.box = b := Option.some.inj (sourceP334L632S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0001.rowP334L632S0O0 p w inside
  · subst k
    have same : P334L632S1O0.box = b := Option.some.inj (sourceP334L632S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0001.rowP334L632S1O0 p w inside
  · subst k
    have same : P334L712S0O0.box = b := Option.some.inj (sourceP334L712S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0001.rowP334L712S0O0 p w inside
  · subst k
    have same : P334L712S1O0.box = b := Option.some.inj (sourceP334L712S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0001.rowP334L712S1O0 p w inside
  · subst k
    have same : P334L712S2O0.box = b := Option.some.inj (sourceP334L712S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0001.rowP334L712S2O0 p w inside
  · subst k
    have same : P334L712S3O0.box = b := Option.some.inj (sourceP334L712S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0001.rowP334L712S3O0 p w inside
  · subst k
    have same : P334L718S0O0.box = b := Option.some.inj (sourceP334L718S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0001.rowP334L718S0O0 p w inside
  · subst k
    have same : P334L718S1O0.box = b := Option.some.inj (sourceP334L718S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0001.rowP334L718S1O0 p w inside
  · subst k
    have same : P334L718S3O0.box = b := Option.some.inj (sourceP334L718S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0001.rowP334L718S3O0 p w inside
  · subst k
    have same : P334L766S0O0.box = b := Option.some.inj (sourceP334L766S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0001.rowP334L766S0O0 p w inside
  · subst k
    have same : P334L887S3O0.box = b := Option.some.inj (sourceP334L887S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0001.rowP334L887S3O0 p w inside
  · subst k
    have same : P334L1064S0O0.box = b := Option.some.inj (sourceP334L1064S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0001.rowP334L1064S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0334Block0001
