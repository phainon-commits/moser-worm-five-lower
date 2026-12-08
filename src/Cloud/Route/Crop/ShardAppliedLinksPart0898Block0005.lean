import Cloud.Route.Crop.AppliedLinksPart0898Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((898,1585,0,0),P898L1585S0O0.box),((898,1585,1,0),P898L1585S1O0.box),((898,1585,2,0),P898L1585S2O0.box),((898,1585,3,0),P898L1585S3O0.box),((898,1591,0,0),P898L1591S0O0.box),((898,1591,1,0),P898L1591S1O0.box),((898,1591,2,0),P898L1591S2O0.box),((898,1591,3,0),P898L1591S3O0.box),((898,1591,7,0),P898L1591S7O0.box),((898,1591,9,0),P898L1591S9O0.box),((898,1591,10,0),P898L1591S10O0.box),((898,1591,13,0),P898L1591S13O0.box),((898,1591,14,0),P898L1591S14O0.box),((898,1647,0,0),P898L1647S0O0.box),((898,1647,1,0),P898L1647S1O0.box),((898,1647,2,0),P898L1647S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP898L1585S0O0 : source (898,1585,0,0) = some P898L1585S0O0.box := by decide +kernel
theorem sourceP898L1585S1O0 : source (898,1585,1,0) = some P898L1585S1O0.box := by decide +kernel
theorem sourceP898L1585S2O0 : source (898,1585,2,0) = some P898L1585S2O0.box := by decide +kernel
theorem sourceP898L1585S3O0 : source (898,1585,3,0) = some P898L1585S3O0.box := by decide +kernel
theorem sourceP898L1591S0O0 : source (898,1591,0,0) = some P898L1591S0O0.box := by decide +kernel
theorem sourceP898L1591S1O0 : source (898,1591,1,0) = some P898L1591S1O0.box := by decide +kernel
theorem sourceP898L1591S2O0 : source (898,1591,2,0) = some P898L1591S2O0.box := by decide +kernel
theorem sourceP898L1591S3O0 : source (898,1591,3,0) = some P898L1591S3O0.box := by decide +kernel
theorem sourceP898L1591S7O0 : source (898,1591,7,0) = some P898L1591S7O0.box := by decide +kernel
theorem sourceP898L1591S9O0 : source (898,1591,9,0) = some P898L1591S9O0.box := by decide +kernel
theorem sourceP898L1591S10O0 : source (898,1591,10,0) = some P898L1591S10O0.box := by decide +kernel
theorem sourceP898L1591S13O0 : source (898,1591,13,0) = some P898L1591S13O0.box := by decide +kernel
theorem sourceP898L1591S14O0 : source (898,1591,14,0) = some P898L1591S14O0.box := by decide +kernel
theorem sourceP898L1647S0O0 : source (898,1647,0,0) = some P898L1647S0O0.box := by decide +kernel
theorem sourceP898L1647S1O0 : source (898,1647,1,0) = some P898L1647S1O0.box := by decide +kernel
theorem sourceP898L1647S2O0 : source (898,1647,2,0) = some P898L1647S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (898,1585,0,0) ∨ k = (898,1585,1,0) ∨ k = (898,1585,2,0) ∨ k = (898,1585,3,0) ∨ k = (898,1591,0,0) ∨ k = (898,1591,1,0) ∨ k = (898,1591,2,0) ∨ k = (898,1591,3,0) ∨ k = (898,1591,7,0) ∨ k = (898,1591,9,0) ∨ k = (898,1591,10,0) ∨ k = (898,1591,13,0) ∨ k = (898,1591,14,0) ∨ k = (898,1647,0,0) ∨ k = (898,1647,1,0) ∨ k = (898,1647,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0898.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P898L1585S0O0.box = b := Option.some.inj (sourceP898L1585S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0005.rowP898L1585S0O0 p w inside
  · subst k
    have same : P898L1585S1O0.box = b := Option.some.inj (sourceP898L1585S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0005.rowP898L1585S1O0 p w inside
  · subst k
    have same : P898L1585S2O0.box = b := Option.some.inj (sourceP898L1585S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0005.rowP898L1585S2O0 p w inside
  · subst k
    have same : P898L1585S3O0.box = b := Option.some.inj (sourceP898L1585S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0005.rowP898L1585S3O0 p w inside
  · subst k
    have same : P898L1591S0O0.box = b := Option.some.inj (sourceP898L1591S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0005.rowP898L1591S0O0 p w inside
  · subst k
    have same : P898L1591S1O0.box = b := Option.some.inj (sourceP898L1591S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0005.rowP898L1591S1O0 p w inside
  · subst k
    have same : P898L1591S2O0.box = b := Option.some.inj (sourceP898L1591S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0005.rowP898L1591S2O0 p w inside
  · subst k
    have same : P898L1591S3O0.box = b := Option.some.inj (sourceP898L1591S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0005.rowP898L1591S3O0 p w inside
  · subst k
    have same : P898L1591S7O0.box = b := Option.some.inj (sourceP898L1591S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0005.rowP898L1591S7O0 p w inside
  · subst k
    have same : P898L1591S9O0.box = b := Option.some.inj (sourceP898L1591S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0005.rowP898L1591S9O0 p w inside
  · subst k
    have same : P898L1591S10O0.box = b := Option.some.inj (sourceP898L1591S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0005.rowP898L1591S10O0 p w inside
  · subst k
    have same : P898L1591S13O0.box = b := Option.some.inj (sourceP898L1591S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0005.rowP898L1591S13O0 p w inside
  · subst k
    have same : P898L1591S14O0.box = b := Option.some.inj (sourceP898L1591S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0005.rowP898L1591S14O0 p w inside
  · subst k
    have same : P898L1647S0O0.box = b := Option.some.inj (sourceP898L1647S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0005.rowP898L1647S0O0 p w inside
  · subst k
    have same : P898L1647S1O0.box = b := Option.some.inj (sourceP898L1647S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0005.rowP898L1647S1O0 p w inside
  · subst k
    have same : P898L1647S2O0.box = b := Option.some.inj (sourceP898L1647S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0005.rowP898L1647S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0005
