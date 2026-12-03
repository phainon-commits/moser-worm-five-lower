import Cloud.Route.Crop.AppliedLinksPart0783Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,1507,10,0),P783L1507S10O0.box),((783,1507,12,0),P783L1507S12O0.box),((783,1507,13,0),P783L1507S13O0.box),((783,1507,14,0),P783L1507S14O0.box),((783,1507,15,0),P783L1507S15O0.box),((783,1507,16,0),P783L1507S16O0.box),((783,1507,17,0),P783L1507S17O0.box),((783,1507,18,0),P783L1507S18O0.box),((783,1507,19,0),P783L1507S19O0.box),((783,1507,20,0),P783L1507S20O0.box),((783,1507,21,0),P783L1507S21O0.box),((783,1507,22,0),P783L1507S22O0.box),((783,1507,23,0),P783L1507S23O0.box),((783,1510,0,0),P783L1510S0O0.box),((783,1510,1,0),P783L1510S1O0.box),((783,1510,3,0),P783L1510S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L1507S10O0 : source (783,1507,10,0) = some P783L1507S10O0.box := by decide +kernel
theorem sourceP783L1507S12O0 : source (783,1507,12,0) = some P783L1507S12O0.box := by decide +kernel
theorem sourceP783L1507S13O0 : source (783,1507,13,0) = some P783L1507S13O0.box := by decide +kernel
theorem sourceP783L1507S14O0 : source (783,1507,14,0) = some P783L1507S14O0.box := by decide +kernel
theorem sourceP783L1507S15O0 : source (783,1507,15,0) = some P783L1507S15O0.box := by decide +kernel
theorem sourceP783L1507S16O0 : source (783,1507,16,0) = some P783L1507S16O0.box := by decide +kernel
theorem sourceP783L1507S17O0 : source (783,1507,17,0) = some P783L1507S17O0.box := by decide +kernel
theorem sourceP783L1507S18O0 : source (783,1507,18,0) = some P783L1507S18O0.box := by decide +kernel
theorem sourceP783L1507S19O0 : source (783,1507,19,0) = some P783L1507S19O0.box := by decide +kernel
theorem sourceP783L1507S20O0 : source (783,1507,20,0) = some P783L1507S20O0.box := by decide +kernel
theorem sourceP783L1507S21O0 : source (783,1507,21,0) = some P783L1507S21O0.box := by decide +kernel
theorem sourceP783L1507S22O0 : source (783,1507,22,0) = some P783L1507S22O0.box := by decide +kernel
theorem sourceP783L1507S23O0 : source (783,1507,23,0) = some P783L1507S23O0.box := by decide +kernel
theorem sourceP783L1510S0O0 : source (783,1510,0,0) = some P783L1510S0O0.box := by decide +kernel
theorem sourceP783L1510S1O0 : source (783,1510,1,0) = some P783L1510S1O0.box := by decide +kernel
theorem sourceP783L1510S3O0 : source (783,1510,3,0) = some P783L1510S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,1507,10,0) ∨ k = (783,1507,12,0) ∨ k = (783,1507,13,0) ∨ k = (783,1507,14,0) ∨ k = (783,1507,15,0) ∨ k = (783,1507,16,0) ∨ k = (783,1507,17,0) ∨ k = (783,1507,18,0) ∨ k = (783,1507,19,0) ∨ k = (783,1507,20,0) ∨ k = (783,1507,21,0) ∨ k = (783,1507,22,0) ∨ k = (783,1507,23,0) ∨ k = (783,1510,0,0) ∨ k = (783,1510,1,0) ∨ k = (783,1510,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L1507S10O0.box = b := Option.some.inj (sourceP783L1507S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0007.rowP783L1507S10O0 p w inside
  · subst k
    have same : P783L1507S12O0.box = b := Option.some.inj (sourceP783L1507S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0007.rowP783L1507S12O0 p w inside
  · subst k
    have same : P783L1507S13O0.box = b := Option.some.inj (sourceP783L1507S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0007.rowP783L1507S13O0 p w inside
  · subst k
    have same : P783L1507S14O0.box = b := Option.some.inj (sourceP783L1507S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0007.rowP783L1507S14O0 p w inside
  · subst k
    have same : P783L1507S15O0.box = b := Option.some.inj (sourceP783L1507S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0007.rowP783L1507S15O0 p w inside
  · subst k
    have same : P783L1507S16O0.box = b := Option.some.inj (sourceP783L1507S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0007.rowP783L1507S16O0 p w inside
  · subst k
    have same : P783L1507S17O0.box = b := Option.some.inj (sourceP783L1507S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0007.rowP783L1507S17O0 p w inside
  · subst k
    have same : P783L1507S18O0.box = b := Option.some.inj (sourceP783L1507S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0007.rowP783L1507S18O0 p w inside
  · subst k
    have same : P783L1507S19O0.box = b := Option.some.inj (sourceP783L1507S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0007.rowP783L1507S19O0 p w inside
  · subst k
    have same : P783L1507S20O0.box = b := Option.some.inj (sourceP783L1507S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0007.rowP783L1507S20O0 p w inside
  · subst k
    have same : P783L1507S21O0.box = b := Option.some.inj (sourceP783L1507S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0007.rowP783L1507S21O0 p w inside
  · subst k
    have same : P783L1507S22O0.box = b := Option.some.inj (sourceP783L1507S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0007.rowP783L1507S22O0 p w inside
  · subst k
    have same : P783L1507S23O0.box = b := Option.some.inj (sourceP783L1507S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0007.rowP783L1507S23O0 p w inside
  · subst k
    have same : P783L1510S0O0.box = b := Option.some.inj (sourceP783L1510S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0007.rowP783L1510S0O0 p w inside
  · subst k
    have same : P783L1510S1O0.box = b := Option.some.inj (sourceP783L1510S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0007.rowP783L1510S1O0 p w inside
  · subst k
    have same : P783L1510S3O0.box = b := Option.some.inj (sourceP783L1510S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0007.rowP783L1510S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0007
