import Cloud.Route.Crop.AppliedLinksPart0369Block0010
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,1471,1,0),P369L1471S1O0.box),((369,1471,2,0),P369L1471S2O0.box),((369,1471,4,0),P369L1471S4O0.box),((369,1475,0,0),P369L1475S0O0.box),((369,1476,0,0),P369L1476S0O0.box),((369,1476,1,0),P369L1476S1O0.box),((369,1476,2,0),P369L1476S2O0.box),((369,1476,3,0),P369L1476S3O0.box),((369,1477,0,0),P369L1477S0O0.box),((369,1477,1,0),P369L1477S1O0.box),((369,1477,2,0),P369L1477S2O0.box),((369,1477,3,0),P369L1477S3O0.box),((369,1484,0,0),P369L1484S0O0.box),((369,1484,1,0),P369L1484S1O0.box),((369,1513,0,0),P369L1513S0O0.box),((369,1567,2,0),P369L1567S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L1471S1O0 : source (369,1471,1,0) = some P369L1471S1O0.box := by decide +kernel
theorem sourceP369L1471S2O0 : source (369,1471,2,0) = some P369L1471S2O0.box := by decide +kernel
theorem sourceP369L1471S4O0 : source (369,1471,4,0) = some P369L1471S4O0.box := by decide +kernel
theorem sourceP369L1475S0O0 : source (369,1475,0,0) = some P369L1475S0O0.box := by decide +kernel
theorem sourceP369L1476S0O0 : source (369,1476,0,0) = some P369L1476S0O0.box := by decide +kernel
theorem sourceP369L1476S1O0 : source (369,1476,1,0) = some P369L1476S1O0.box := by decide +kernel
theorem sourceP369L1476S2O0 : source (369,1476,2,0) = some P369L1476S2O0.box := by decide +kernel
theorem sourceP369L1476S3O0 : source (369,1476,3,0) = some P369L1476S3O0.box := by decide +kernel
theorem sourceP369L1477S0O0 : source (369,1477,0,0) = some P369L1477S0O0.box := by decide +kernel
theorem sourceP369L1477S1O0 : source (369,1477,1,0) = some P369L1477S1O0.box := by decide +kernel
theorem sourceP369L1477S2O0 : source (369,1477,2,0) = some P369L1477S2O0.box := by decide +kernel
theorem sourceP369L1477S3O0 : source (369,1477,3,0) = some P369L1477S3O0.box := by decide +kernel
theorem sourceP369L1484S0O0 : source (369,1484,0,0) = some P369L1484S0O0.box := by decide +kernel
theorem sourceP369L1484S1O0 : source (369,1484,1,0) = some P369L1484S1O0.box := by decide +kernel
theorem sourceP369L1513S0O0 : source (369,1513,0,0) = some P369L1513S0O0.box := by decide +kernel
theorem sourceP369L1567S2O0 : source (369,1567,2,0) = some P369L1567S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,1471,1,0) ∨ k = (369,1471,2,0) ∨ k = (369,1471,4,0) ∨ k = (369,1475,0,0) ∨ k = (369,1476,0,0) ∨ k = (369,1476,1,0) ∨ k = (369,1476,2,0) ∨ k = (369,1476,3,0) ∨ k = (369,1477,0,0) ∨ k = (369,1477,1,0) ∨ k = (369,1477,2,0) ∨ k = (369,1477,3,0) ∨ k = (369,1484,0,0) ∨ k = (369,1484,1,0) ∨ k = (369,1513,0,0) ∨ k = (369,1567,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L1471S1O0.box = b := Option.some.inj (sourceP369L1471S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0010.rowP369L1471S1O0 p w inside
  · subst k
    have same : P369L1471S2O0.box = b := Option.some.inj (sourceP369L1471S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0010.rowP369L1471S2O0 p w inside
  · subst k
    have same : P369L1471S4O0.box = b := Option.some.inj (sourceP369L1471S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0010.rowP369L1471S4O0 p w inside
  · subst k
    have same : P369L1475S0O0.box = b := Option.some.inj (sourceP369L1475S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0010.rowP369L1475S0O0 p w inside
  · subst k
    have same : P369L1476S0O0.box = b := Option.some.inj (sourceP369L1476S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0010.rowP369L1476S0O0 p w inside
  · subst k
    have same : P369L1476S1O0.box = b := Option.some.inj (sourceP369L1476S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0010.rowP369L1476S1O0 p w inside
  · subst k
    have same : P369L1476S2O0.box = b := Option.some.inj (sourceP369L1476S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0010.rowP369L1476S2O0 p w inside
  · subst k
    have same : P369L1476S3O0.box = b := Option.some.inj (sourceP369L1476S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0010.rowP369L1476S3O0 p w inside
  · subst k
    have same : P369L1477S0O0.box = b := Option.some.inj (sourceP369L1477S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0010.rowP369L1477S0O0 p w inside
  · subst k
    have same : P369L1477S1O0.box = b := Option.some.inj (sourceP369L1477S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0010.rowP369L1477S1O0 p w inside
  · subst k
    have same : P369L1477S2O0.box = b := Option.some.inj (sourceP369L1477S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0010.rowP369L1477S2O0 p w inside
  · subst k
    have same : P369L1477S3O0.box = b := Option.some.inj (sourceP369L1477S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0010.rowP369L1477S3O0 p w inside
  · subst k
    have same : P369L1484S0O0.box = b := Option.some.inj (sourceP369L1484S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0010.rowP369L1484S0O0 p w inside
  · subst k
    have same : P369L1484S1O0.box = b := Option.some.inj (sourceP369L1484S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0010.rowP369L1484S1O0 p w inside
  · subst k
    have same : P369L1513S0O0.box = b := Option.some.inj (sourceP369L1513S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0010.rowP369L1513S0O0 p w inside
  · subst k
    have same : P369L1567S2O0.box = b := Option.some.inj (sourceP369L1567S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0010.rowP369L1567S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0010
