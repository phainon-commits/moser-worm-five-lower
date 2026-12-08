import Cloud.Route.Crop.AppliedLinksPart0113Block0018
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0018
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,1348,3,0),P113L1348S3O0.box),((113,1349,1,0),P113L1349S1O0.box),((113,1371,0,0),P113L1371S0O0.box),((113,1387,0,0),P113L1387S0O0.box),((113,1388,0,0),P113L1388S0O0.box),((113,1392,0,0),P113L1392S0O0.box),((113,1392,1,0),P113L1392S1O0.box),((113,1395,0,0),P113L1395S0O0.box),((113,1397,0,0),P113L1397S0O0.box),((113,1397,1,0),P113L1397S1O0.box),((113,1406,1,0),P113L1406S1O0.box),((113,1409,0,0),P113L1409S0O0.box),((113,1409,1,0),P113L1409S1O0.box),((113,1409,2,0),P113L1409S2O0.box),((113,1409,3,0),P113L1409S3O0.box),((113,1409,4,0),P113L1409S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L1348S3O0 : source (113,1348,3,0) = some P113L1348S3O0.box := by decide +kernel
theorem sourceP113L1349S1O0 : source (113,1349,1,0) = some P113L1349S1O0.box := by decide +kernel
theorem sourceP113L1371S0O0 : source (113,1371,0,0) = some P113L1371S0O0.box := by decide +kernel
theorem sourceP113L1387S0O0 : source (113,1387,0,0) = some P113L1387S0O0.box := by decide +kernel
theorem sourceP113L1388S0O0 : source (113,1388,0,0) = some P113L1388S0O0.box := by decide +kernel
theorem sourceP113L1392S0O0 : source (113,1392,0,0) = some P113L1392S0O0.box := by decide +kernel
theorem sourceP113L1392S1O0 : source (113,1392,1,0) = some P113L1392S1O0.box := by decide +kernel
theorem sourceP113L1395S0O0 : source (113,1395,0,0) = some P113L1395S0O0.box := by decide +kernel
theorem sourceP113L1397S0O0 : source (113,1397,0,0) = some P113L1397S0O0.box := by decide +kernel
theorem sourceP113L1397S1O0 : source (113,1397,1,0) = some P113L1397S1O0.box := by decide +kernel
theorem sourceP113L1406S1O0 : source (113,1406,1,0) = some P113L1406S1O0.box := by decide +kernel
theorem sourceP113L1409S0O0 : source (113,1409,0,0) = some P113L1409S0O0.box := by decide +kernel
theorem sourceP113L1409S1O0 : source (113,1409,1,0) = some P113L1409S1O0.box := by decide +kernel
theorem sourceP113L1409S2O0 : source (113,1409,2,0) = some P113L1409S2O0.box := by decide +kernel
theorem sourceP113L1409S3O0 : source (113,1409,3,0) = some P113L1409S3O0.box := by decide +kernel
theorem sourceP113L1409S4O0 : source (113,1409,4,0) = some P113L1409S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,1348,3,0) ∨ k = (113,1349,1,0) ∨ k = (113,1371,0,0) ∨ k = (113,1387,0,0) ∨ k = (113,1388,0,0) ∨ k = (113,1392,0,0) ∨ k = (113,1392,1,0) ∨ k = (113,1395,0,0) ∨ k = (113,1397,0,0) ∨ k = (113,1397,1,0) ∨ k = (113,1406,1,0) ∨ k = (113,1409,0,0) ∨ k = (113,1409,1,0) ∨ k = (113,1409,2,0) ∨ k = (113,1409,3,0) ∨ k = (113,1409,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L1348S3O0.box = b := Option.some.inj (sourceP113L1348S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0018.rowP113L1348S3O0 p w inside
  · subst k
    have same : P113L1349S1O0.box = b := Option.some.inj (sourceP113L1349S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0018.rowP113L1349S1O0 p w inside
  · subst k
    have same : P113L1371S0O0.box = b := Option.some.inj (sourceP113L1371S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0018.rowP113L1371S0O0 p w inside
  · subst k
    have same : P113L1387S0O0.box = b := Option.some.inj (sourceP113L1387S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0018.rowP113L1387S0O0 p w inside
  · subst k
    have same : P113L1388S0O0.box = b := Option.some.inj (sourceP113L1388S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0018.rowP113L1388S0O0 p w inside
  · subst k
    have same : P113L1392S0O0.box = b := Option.some.inj (sourceP113L1392S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0018.rowP113L1392S0O0 p w inside
  · subst k
    have same : P113L1392S1O0.box = b := Option.some.inj (sourceP113L1392S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0018.rowP113L1392S1O0 p w inside
  · subst k
    have same : P113L1395S0O0.box = b := Option.some.inj (sourceP113L1395S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0018.rowP113L1395S0O0 p w inside
  · subst k
    have same : P113L1397S0O0.box = b := Option.some.inj (sourceP113L1397S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0018.rowP113L1397S0O0 p w inside
  · subst k
    have same : P113L1397S1O0.box = b := Option.some.inj (sourceP113L1397S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0018.rowP113L1397S1O0 p w inside
  · subst k
    have same : P113L1406S1O0.box = b := Option.some.inj (sourceP113L1406S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0018.rowP113L1406S1O0 p w inside
  · subst k
    have same : P113L1409S0O0.box = b := Option.some.inj (sourceP113L1409S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0018.rowP113L1409S0O0 p w inside
  · subst k
    have same : P113L1409S1O0.box = b := Option.some.inj (sourceP113L1409S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0018.rowP113L1409S1O0 p w inside
  · subst k
    have same : P113L1409S2O0.box = b := Option.some.inj (sourceP113L1409S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0018.rowP113L1409S2O0 p w inside
  · subst k
    have same : P113L1409S3O0.box = b := Option.some.inj (sourceP113L1409S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0018.rowP113L1409S3O0 p w inside
  · subst k
    have same : P113L1409S4O0.box = b := Option.some.inj (sourceP113L1409S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0018.rowP113L1409S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0018
