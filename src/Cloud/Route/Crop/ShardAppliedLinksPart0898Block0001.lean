import Cloud.Route.Crop.AppliedLinksPart0898Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((898,651,11,0),P898L651S11O0.box),((898,654,2,0),P898L654S2O0.box),((898,654,3,0),P898L654S3O0.box),((898,654,4,0),P898L654S4O0.box),((898,654,5,0),P898L654S5O0.box),((898,654,6,0),P898L654S6O0.box),((898,654,7,0),P898L654S7O0.box),((898,654,8,0),P898L654S8O0.box),((898,654,13,0),P898L654S13O0.box),((898,654,14,0),P898L654S14O0.box),((898,654,17,0),P898L654S17O0.box),((898,654,18,0),P898L654S18O0.box),((898,654,19,0),P898L654S19O0.box),((898,654,20,0),P898L654S20O0.box),((898,654,21,0),P898L654S21O0.box),((898,654,22,0),P898L654S22O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP898L651S11O0 : source (898,651,11,0) = some P898L651S11O0.box := by decide +kernel
theorem sourceP898L654S2O0 : source (898,654,2,0) = some P898L654S2O0.box := by decide +kernel
theorem sourceP898L654S3O0 : source (898,654,3,0) = some P898L654S3O0.box := by decide +kernel
theorem sourceP898L654S4O0 : source (898,654,4,0) = some P898L654S4O0.box := by decide +kernel
theorem sourceP898L654S5O0 : source (898,654,5,0) = some P898L654S5O0.box := by decide +kernel
theorem sourceP898L654S6O0 : source (898,654,6,0) = some P898L654S6O0.box := by decide +kernel
theorem sourceP898L654S7O0 : source (898,654,7,0) = some P898L654S7O0.box := by decide +kernel
theorem sourceP898L654S8O0 : source (898,654,8,0) = some P898L654S8O0.box := by decide +kernel
theorem sourceP898L654S13O0 : source (898,654,13,0) = some P898L654S13O0.box := by decide +kernel
theorem sourceP898L654S14O0 : source (898,654,14,0) = some P898L654S14O0.box := by decide +kernel
theorem sourceP898L654S17O0 : source (898,654,17,0) = some P898L654S17O0.box := by decide +kernel
theorem sourceP898L654S18O0 : source (898,654,18,0) = some P898L654S18O0.box := by decide +kernel
theorem sourceP898L654S19O0 : source (898,654,19,0) = some P898L654S19O0.box := by decide +kernel
theorem sourceP898L654S20O0 : source (898,654,20,0) = some P898L654S20O0.box := by decide +kernel
theorem sourceP898L654S21O0 : source (898,654,21,0) = some P898L654S21O0.box := by decide +kernel
theorem sourceP898L654S22O0 : source (898,654,22,0) = some P898L654S22O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (898,651,11,0) ∨ k = (898,654,2,0) ∨ k = (898,654,3,0) ∨ k = (898,654,4,0) ∨ k = (898,654,5,0) ∨ k = (898,654,6,0) ∨ k = (898,654,7,0) ∨ k = (898,654,8,0) ∨ k = (898,654,13,0) ∨ k = (898,654,14,0) ∨ k = (898,654,17,0) ∨ k = (898,654,18,0) ∨ k = (898,654,19,0) ∨ k = (898,654,20,0) ∨ k = (898,654,21,0) ∨ k = (898,654,22,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0898.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P898L651S11O0.box = b := Option.some.inj (sourceP898L651S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0001.rowP898L651S11O0 p w inside
  · subst k
    have same : P898L654S2O0.box = b := Option.some.inj (sourceP898L654S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0001.rowP898L654S2O0 p w inside
  · subst k
    have same : P898L654S3O0.box = b := Option.some.inj (sourceP898L654S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0001.rowP898L654S3O0 p w inside
  · subst k
    have same : P898L654S4O0.box = b := Option.some.inj (sourceP898L654S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0001.rowP898L654S4O0 p w inside
  · subst k
    have same : P898L654S5O0.box = b := Option.some.inj (sourceP898L654S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0001.rowP898L654S5O0 p w inside
  · subst k
    have same : P898L654S6O0.box = b := Option.some.inj (sourceP898L654S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0001.rowP898L654S6O0 p w inside
  · subst k
    have same : P898L654S7O0.box = b := Option.some.inj (sourceP898L654S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0001.rowP898L654S7O0 p w inside
  · subst k
    have same : P898L654S8O0.box = b := Option.some.inj (sourceP898L654S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0001.rowP898L654S8O0 p w inside
  · subst k
    have same : P898L654S13O0.box = b := Option.some.inj (sourceP898L654S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0001.rowP898L654S13O0 p w inside
  · subst k
    have same : P898L654S14O0.box = b := Option.some.inj (sourceP898L654S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0001.rowP898L654S14O0 p w inside
  · subst k
    have same : P898L654S17O0.box = b := Option.some.inj (sourceP898L654S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0001.rowP898L654S17O0 p w inside
  · subst k
    have same : P898L654S18O0.box = b := Option.some.inj (sourceP898L654S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0001.rowP898L654S18O0 p w inside
  · subst k
    have same : P898L654S19O0.box = b := Option.some.inj (sourceP898L654S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0001.rowP898L654S19O0 p w inside
  · subst k
    have same : P898L654S20O0.box = b := Option.some.inj (sourceP898L654S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0001.rowP898L654S20O0 p w inside
  · subst k
    have same : P898L654S21O0.box = b := Option.some.inj (sourceP898L654S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0001.rowP898L654S21O0 p w inside
  · subst k
    have same : P898L654S22O0.box = b := Option.some.inj (sourceP898L654S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0001.rowP898L654S22O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0001
