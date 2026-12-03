import Cloud.Route.Crop.AppliedLinksPart0369Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,1246,1,0),P369L1246S1O0.box),((369,1246,2,0),P369L1246S2O0.box),((369,1246,3,0),P369L1246S3O0.box),((369,1246,8,0),P369L1246S8O0.box),((369,1246,9,0),P369L1246S9O0.box),((369,1246,11,0),P369L1246S11O0.box),((369,1246,12,0),P369L1246S12O0.box),((369,1246,19,0),P369L1246S19O0.box),((369,1246,20,0),P369L1246S20O0.box),((369,1246,21,0),P369L1246S21O0.box),((369,1347,4,0),P369L1347S4O0.box),((369,1350,0,0),P369L1350S0O0.box),((369,1350,1,0),P369L1350S1O0.box),((369,1350,2,0),P369L1350S2O0.box),((369,1350,5,0),P369L1350S5O0.box),((369,1350,6,0),P369L1350S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L1246S1O0 : source (369,1246,1,0) = some P369L1246S1O0.box := by decide +kernel
theorem sourceP369L1246S2O0 : source (369,1246,2,0) = some P369L1246S2O0.box := by decide +kernel
theorem sourceP369L1246S3O0 : source (369,1246,3,0) = some P369L1246S3O0.box := by decide +kernel
theorem sourceP369L1246S8O0 : source (369,1246,8,0) = some P369L1246S8O0.box := by decide +kernel
theorem sourceP369L1246S9O0 : source (369,1246,9,0) = some P369L1246S9O0.box := by decide +kernel
theorem sourceP369L1246S11O0 : source (369,1246,11,0) = some P369L1246S11O0.box := by decide +kernel
theorem sourceP369L1246S12O0 : source (369,1246,12,0) = some P369L1246S12O0.box := by decide +kernel
theorem sourceP369L1246S19O0 : source (369,1246,19,0) = some P369L1246S19O0.box := by decide +kernel
theorem sourceP369L1246S20O0 : source (369,1246,20,0) = some P369L1246S20O0.box := by decide +kernel
theorem sourceP369L1246S21O0 : source (369,1246,21,0) = some P369L1246S21O0.box := by decide +kernel
theorem sourceP369L1347S4O0 : source (369,1347,4,0) = some P369L1347S4O0.box := by decide +kernel
theorem sourceP369L1350S0O0 : source (369,1350,0,0) = some P369L1350S0O0.box := by decide +kernel
theorem sourceP369L1350S1O0 : source (369,1350,1,0) = some P369L1350S1O0.box := by decide +kernel
theorem sourceP369L1350S2O0 : source (369,1350,2,0) = some P369L1350S2O0.box := by decide +kernel
theorem sourceP369L1350S5O0 : source (369,1350,5,0) = some P369L1350S5O0.box := by decide +kernel
theorem sourceP369L1350S6O0 : source (369,1350,6,0) = some P369L1350S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,1246,1,0) ∨ k = (369,1246,2,0) ∨ k = (369,1246,3,0) ∨ k = (369,1246,8,0) ∨ k = (369,1246,9,0) ∨ k = (369,1246,11,0) ∨ k = (369,1246,12,0) ∨ k = (369,1246,19,0) ∨ k = (369,1246,20,0) ∨ k = (369,1246,21,0) ∨ k = (369,1347,4,0) ∨ k = (369,1350,0,0) ∨ k = (369,1350,1,0) ∨ k = (369,1350,2,0) ∨ k = (369,1350,5,0) ∨ k = (369,1350,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L1246S1O0.box = b := Option.some.inj (sourceP369L1246S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0007.rowP369L1246S1O0 p w inside
  · subst k
    have same : P369L1246S2O0.box = b := Option.some.inj (sourceP369L1246S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0007.rowP369L1246S2O0 p w inside
  · subst k
    have same : P369L1246S3O0.box = b := Option.some.inj (sourceP369L1246S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0007.rowP369L1246S3O0 p w inside
  · subst k
    have same : P369L1246S8O0.box = b := Option.some.inj (sourceP369L1246S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0007.rowP369L1246S8O0 p w inside
  · subst k
    have same : P369L1246S9O0.box = b := Option.some.inj (sourceP369L1246S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0007.rowP369L1246S9O0 p w inside
  · subst k
    have same : P369L1246S11O0.box = b := Option.some.inj (sourceP369L1246S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0007.rowP369L1246S11O0 p w inside
  · subst k
    have same : P369L1246S12O0.box = b := Option.some.inj (sourceP369L1246S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0007.rowP369L1246S12O0 p w inside
  · subst k
    have same : P369L1246S19O0.box = b := Option.some.inj (sourceP369L1246S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0007.rowP369L1246S19O0 p w inside
  · subst k
    have same : P369L1246S20O0.box = b := Option.some.inj (sourceP369L1246S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0007.rowP369L1246S20O0 p w inside
  · subst k
    have same : P369L1246S21O0.box = b := Option.some.inj (sourceP369L1246S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0007.rowP369L1246S21O0 p w inside
  · subst k
    have same : P369L1347S4O0.box = b := Option.some.inj (sourceP369L1347S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0007.rowP369L1347S4O0 p w inside
  · subst k
    have same : P369L1350S0O0.box = b := Option.some.inj (sourceP369L1350S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0007.rowP369L1350S0O0 p w inside
  · subst k
    have same : P369L1350S1O0.box = b := Option.some.inj (sourceP369L1350S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0007.rowP369L1350S1O0 p w inside
  · subst k
    have same : P369L1350S2O0.box = b := Option.some.inj (sourceP369L1350S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0007.rowP369L1350S2O0 p w inside
  · subst k
    have same : P369L1350S5O0.box = b := Option.some.inj (sourceP369L1350S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0007.rowP369L1350S5O0 p w inside
  · subst k
    have same : P369L1350S6O0.box = b := Option.some.inj (sourceP369L1350S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0007.rowP369L1350S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0007
