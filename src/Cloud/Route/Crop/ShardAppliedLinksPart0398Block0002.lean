import Cloud.Route.Crop.AppliedLinksPart0398Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0398Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((398,1137,3,0),P398L1137S3O0.box),((398,1137,4,0),P398L1137S4O0.box),((398,1281,0,0),P398L1281S0O0.box),((398,1299,0,0),P398L1299S0O0.box),((398,1416,3,0),P398L1416S3O0.box),((398,1416,9,0),P398L1416S9O0.box),((398,1428,1,0),P398L1428S1O0.box),((398,1428,5,0),P398L1428S5O0.box),((398,1428,15,0),P398L1428S15O0.box),((398,1507,0,0),P398L1507S0O0.box),((398,1507,1,0),P398L1507S1O0.box),((398,1794,3,0),P398L1794S3O0.box),((398,1794,5,0),P398L1794S5O0.box),((398,1794,6,0),P398L1794S6O0.box),((398,1794,7,0),P398L1794S7O0.box),((398,1794,8,0),P398L1794S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP398L1137S3O0 : source (398,1137,3,0) = some P398L1137S3O0.box := by decide +kernel
theorem sourceP398L1137S4O0 : source (398,1137,4,0) = some P398L1137S4O0.box := by decide +kernel
theorem sourceP398L1281S0O0 : source (398,1281,0,0) = some P398L1281S0O0.box := by decide +kernel
theorem sourceP398L1299S0O0 : source (398,1299,0,0) = some P398L1299S0O0.box := by decide +kernel
theorem sourceP398L1416S3O0 : source (398,1416,3,0) = some P398L1416S3O0.box := by decide +kernel
theorem sourceP398L1416S9O0 : source (398,1416,9,0) = some P398L1416S9O0.box := by decide +kernel
theorem sourceP398L1428S1O0 : source (398,1428,1,0) = some P398L1428S1O0.box := by decide +kernel
theorem sourceP398L1428S5O0 : source (398,1428,5,0) = some P398L1428S5O0.box := by decide +kernel
theorem sourceP398L1428S15O0 : source (398,1428,15,0) = some P398L1428S15O0.box := by decide +kernel
theorem sourceP398L1507S0O0 : source (398,1507,0,0) = some P398L1507S0O0.box := by decide +kernel
theorem sourceP398L1507S1O0 : source (398,1507,1,0) = some P398L1507S1O0.box := by decide +kernel
theorem sourceP398L1794S3O0 : source (398,1794,3,0) = some P398L1794S3O0.box := by decide +kernel
theorem sourceP398L1794S5O0 : source (398,1794,5,0) = some P398L1794S5O0.box := by decide +kernel
theorem sourceP398L1794S6O0 : source (398,1794,6,0) = some P398L1794S6O0.box := by decide +kernel
theorem sourceP398L1794S7O0 : source (398,1794,7,0) = some P398L1794S7O0.box := by decide +kernel
theorem sourceP398L1794S8O0 : source (398,1794,8,0) = some P398L1794S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (398,1137,3,0) ∨ k = (398,1137,4,0) ∨ k = (398,1281,0,0) ∨ k = (398,1299,0,0) ∨ k = (398,1416,3,0) ∨ k = (398,1416,9,0) ∨ k = (398,1428,1,0) ∨ k = (398,1428,5,0) ∨ k = (398,1428,15,0) ∨ k = (398,1507,0,0) ∨ k = (398,1507,1,0) ∨ k = (398,1794,3,0) ∨ k = (398,1794,5,0) ∨ k = (398,1794,6,0) ∨ k = (398,1794,7,0) ∨ k = (398,1794,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0398.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P398L1137S3O0.box = b := Option.some.inj (sourceP398L1137S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0002.rowP398L1137S3O0 p w inside
  · subst k
    have same : P398L1137S4O0.box = b := Option.some.inj (sourceP398L1137S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0002.rowP398L1137S4O0 p w inside
  · subst k
    have same : P398L1281S0O0.box = b := Option.some.inj (sourceP398L1281S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0002.rowP398L1281S0O0 p w inside
  · subst k
    have same : P398L1299S0O0.box = b := Option.some.inj (sourceP398L1299S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0002.rowP398L1299S0O0 p w inside
  · subst k
    have same : P398L1416S3O0.box = b := Option.some.inj (sourceP398L1416S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0002.rowP398L1416S3O0 p w inside
  · subst k
    have same : P398L1416S9O0.box = b := Option.some.inj (sourceP398L1416S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0002.rowP398L1416S9O0 p w inside
  · subst k
    have same : P398L1428S1O0.box = b := Option.some.inj (sourceP398L1428S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0002.rowP398L1428S1O0 p w inside
  · subst k
    have same : P398L1428S5O0.box = b := Option.some.inj (sourceP398L1428S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0002.rowP398L1428S5O0 p w inside
  · subst k
    have same : P398L1428S15O0.box = b := Option.some.inj (sourceP398L1428S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0002.rowP398L1428S15O0 p w inside
  · subst k
    have same : P398L1507S0O0.box = b := Option.some.inj (sourceP398L1507S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0002.rowP398L1507S0O0 p w inside
  · subst k
    have same : P398L1507S1O0.box = b := Option.some.inj (sourceP398L1507S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0002.rowP398L1507S1O0 p w inside
  · subst k
    have same : P398L1794S3O0.box = b := Option.some.inj (sourceP398L1794S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0002.rowP398L1794S3O0 p w inside
  · subst k
    have same : P398L1794S5O0.box = b := Option.some.inj (sourceP398L1794S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0002.rowP398L1794S5O0 p w inside
  · subst k
    have same : P398L1794S6O0.box = b := Option.some.inj (sourceP398L1794S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0002.rowP398L1794S6O0 p w inside
  · subst k
    have same : P398L1794S7O0.box = b := Option.some.inj (sourceP398L1794S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0002.rowP398L1794S7O0 p w inside
  · subst k
    have same : P398L1794S8O0.box = b := Option.some.inj (sourceP398L1794S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0398Block0002.rowP398L1794S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0398Block0002
