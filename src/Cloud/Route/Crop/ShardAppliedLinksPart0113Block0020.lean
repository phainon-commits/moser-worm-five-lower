import Cloud.Route.Crop.AppliedLinksPart0113Block0020
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0020
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,1725,5,0),P113L1725S5O0.box),((113,1725,6,0),P113L1725S6O0.box),((113,1725,7,0),P113L1725S7O0.box),((113,1725,8,0),P113L1725S8O0.box),((113,1781,2,0),P113L1781S2O0.box),((113,1781,3,0),P113L1781S3O0.box),((113,1781,4,0),P113L1781S4O0.box),((113,1781,6,0),P113L1781S6O0.box),((113,1781,8,0),P113L1781S8O0.box),((113,1781,16,0),P113L1781S16O0.box),((113,1781,18,0),P113L1781S18O0.box),((113,1781,20,0),P113L1781S20O0.box),((113,1781,22,0),P113L1781S22O0.box),((113,1781,31,0),P113L1781S31O0.box),((113,1781,36,0),P113L1781S36O0.box),((113,1781,38,0),P113L1781S38O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L1725S5O0 : source (113,1725,5,0) = some P113L1725S5O0.box := by decide +kernel
theorem sourceP113L1725S6O0 : source (113,1725,6,0) = some P113L1725S6O0.box := by decide +kernel
theorem sourceP113L1725S7O0 : source (113,1725,7,0) = some P113L1725S7O0.box := by decide +kernel
theorem sourceP113L1725S8O0 : source (113,1725,8,0) = some P113L1725S8O0.box := by decide +kernel
theorem sourceP113L1781S2O0 : source (113,1781,2,0) = some P113L1781S2O0.box := by decide +kernel
theorem sourceP113L1781S3O0 : source (113,1781,3,0) = some P113L1781S3O0.box := by decide +kernel
theorem sourceP113L1781S4O0 : source (113,1781,4,0) = some P113L1781S4O0.box := by decide +kernel
theorem sourceP113L1781S6O0 : source (113,1781,6,0) = some P113L1781S6O0.box := by decide +kernel
theorem sourceP113L1781S8O0 : source (113,1781,8,0) = some P113L1781S8O0.box := by decide +kernel
theorem sourceP113L1781S16O0 : source (113,1781,16,0) = some P113L1781S16O0.box := by decide +kernel
theorem sourceP113L1781S18O0 : source (113,1781,18,0) = some P113L1781S18O0.box := by decide +kernel
theorem sourceP113L1781S20O0 : source (113,1781,20,0) = some P113L1781S20O0.box := by decide +kernel
theorem sourceP113L1781S22O0 : source (113,1781,22,0) = some P113L1781S22O0.box := by decide +kernel
theorem sourceP113L1781S31O0 : source (113,1781,31,0) = some P113L1781S31O0.box := by decide +kernel
theorem sourceP113L1781S36O0 : source (113,1781,36,0) = some P113L1781S36O0.box := by decide +kernel
theorem sourceP113L1781S38O0 : source (113,1781,38,0) = some P113L1781S38O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,1725,5,0) ∨ k = (113,1725,6,0) ∨ k = (113,1725,7,0) ∨ k = (113,1725,8,0) ∨ k = (113,1781,2,0) ∨ k = (113,1781,3,0) ∨ k = (113,1781,4,0) ∨ k = (113,1781,6,0) ∨ k = (113,1781,8,0) ∨ k = (113,1781,16,0) ∨ k = (113,1781,18,0) ∨ k = (113,1781,20,0) ∨ k = (113,1781,22,0) ∨ k = (113,1781,31,0) ∨ k = (113,1781,36,0) ∨ k = (113,1781,38,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L1725S5O0.box = b := Option.some.inj (sourceP113L1725S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0020.rowP113L1725S5O0 p w inside
  · subst k
    have same : P113L1725S6O0.box = b := Option.some.inj (sourceP113L1725S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0020.rowP113L1725S6O0 p w inside
  · subst k
    have same : P113L1725S7O0.box = b := Option.some.inj (sourceP113L1725S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0020.rowP113L1725S7O0 p w inside
  · subst k
    have same : P113L1725S8O0.box = b := Option.some.inj (sourceP113L1725S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0020.rowP113L1725S8O0 p w inside
  · subst k
    have same : P113L1781S2O0.box = b := Option.some.inj (sourceP113L1781S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0020.rowP113L1781S2O0 p w inside
  · subst k
    have same : P113L1781S3O0.box = b := Option.some.inj (sourceP113L1781S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0020.rowP113L1781S3O0 p w inside
  · subst k
    have same : P113L1781S4O0.box = b := Option.some.inj (sourceP113L1781S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0020.rowP113L1781S4O0 p w inside
  · subst k
    have same : P113L1781S6O0.box = b := Option.some.inj (sourceP113L1781S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0020.rowP113L1781S6O0 p w inside
  · subst k
    have same : P113L1781S8O0.box = b := Option.some.inj (sourceP113L1781S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0020.rowP113L1781S8O0 p w inside
  · subst k
    have same : P113L1781S16O0.box = b := Option.some.inj (sourceP113L1781S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0020.rowP113L1781S16O0 p w inside
  · subst k
    have same : P113L1781S18O0.box = b := Option.some.inj (sourceP113L1781S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0020.rowP113L1781S18O0 p w inside
  · subst k
    have same : P113L1781S20O0.box = b := Option.some.inj (sourceP113L1781S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0020.rowP113L1781S20O0 p w inside
  · subst k
    have same : P113L1781S22O0.box = b := Option.some.inj (sourceP113L1781S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0020.rowP113L1781S22O0 p w inside
  · subst k
    have same : P113L1781S31O0.box = b := Option.some.inj (sourceP113L1781S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0020.rowP113L1781S31O0 p w inside
  · subst k
    have same : P113L1781S36O0.box = b := Option.some.inj (sourceP113L1781S36O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0020.rowP113L1781S36O0 p w inside
  · subst k
    have same : P113L1781S38O0.box = b := Option.some.inj (sourceP113L1781S38O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0020.rowP113L1781S38O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0020
