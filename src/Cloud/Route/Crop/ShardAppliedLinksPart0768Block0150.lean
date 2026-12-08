import Cloud.Route.Crop.AppliedLinksPart0768Block0150
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0150
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27686,15,0),P768L27686S15O0.box),((768,27686,16,0),P768L27686S16O0.box),((768,27686,17,0),P768L27686S17O0.box),((768,27686,18,0),P768L27686S18O0.box),((768,27686,19,0),P768L27686S19O0.box),((768,27686,20,0),P768L27686S20O0.box),((768,27686,21,0),P768L27686S21O0.box),((768,27686,22,0),P768L27686S22O0.box),((768,27688,1,0),P768L27688S1O0.box),((768,27688,2,0),P768L27688S2O0.box),((768,27688,3,0),P768L27688S3O0.box),((768,27688,4,0),P768L27688S4O0.box),((768,27688,5,0),P768L27688S5O0.box),((768,27688,6,0),P768L27688S6O0.box),((768,27688,7,0),P768L27688S7O0.box),((768,27688,8,0),P768L27688S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27686S15O0 : source (768,27686,15,0) = some P768L27686S15O0.box := by decide +kernel
theorem sourceP768L27686S16O0 : source (768,27686,16,0) = some P768L27686S16O0.box := by decide +kernel
theorem sourceP768L27686S17O0 : source (768,27686,17,0) = some P768L27686S17O0.box := by decide +kernel
theorem sourceP768L27686S18O0 : source (768,27686,18,0) = some P768L27686S18O0.box := by decide +kernel
theorem sourceP768L27686S19O0 : source (768,27686,19,0) = some P768L27686S19O0.box := by decide +kernel
theorem sourceP768L27686S20O0 : source (768,27686,20,0) = some P768L27686S20O0.box := by decide +kernel
theorem sourceP768L27686S21O0 : source (768,27686,21,0) = some P768L27686S21O0.box := by decide +kernel
theorem sourceP768L27686S22O0 : source (768,27686,22,0) = some P768L27686S22O0.box := by decide +kernel
theorem sourceP768L27688S1O0 : source (768,27688,1,0) = some P768L27688S1O0.box := by decide +kernel
theorem sourceP768L27688S2O0 : source (768,27688,2,0) = some P768L27688S2O0.box := by decide +kernel
theorem sourceP768L27688S3O0 : source (768,27688,3,0) = some P768L27688S3O0.box := by decide +kernel
theorem sourceP768L27688S4O0 : source (768,27688,4,0) = some P768L27688S4O0.box := by decide +kernel
theorem sourceP768L27688S5O0 : source (768,27688,5,0) = some P768L27688S5O0.box := by decide +kernel
theorem sourceP768L27688S6O0 : source (768,27688,6,0) = some P768L27688S6O0.box := by decide +kernel
theorem sourceP768L27688S7O0 : source (768,27688,7,0) = some P768L27688S7O0.box := by decide +kernel
theorem sourceP768L27688S8O0 : source (768,27688,8,0) = some P768L27688S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27686,15,0) ∨ k = (768,27686,16,0) ∨ k = (768,27686,17,0) ∨ k = (768,27686,18,0) ∨ k = (768,27686,19,0) ∨ k = (768,27686,20,0) ∨ k = (768,27686,21,0) ∨ k = (768,27686,22,0) ∨ k = (768,27688,1,0) ∨ k = (768,27688,2,0) ∨ k = (768,27688,3,0) ∨ k = (768,27688,4,0) ∨ k = (768,27688,5,0) ∨ k = (768,27688,6,0) ∨ k = (768,27688,7,0) ∨ k = (768,27688,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27686S15O0.box = b := Option.some.inj (sourceP768L27686S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0150.rowP768L27686S15O0 p w inside
  · subst k
    have same : P768L27686S16O0.box = b := Option.some.inj (sourceP768L27686S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0150.rowP768L27686S16O0 p w inside
  · subst k
    have same : P768L27686S17O0.box = b := Option.some.inj (sourceP768L27686S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0150.rowP768L27686S17O0 p w inside
  · subst k
    have same : P768L27686S18O0.box = b := Option.some.inj (sourceP768L27686S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0150.rowP768L27686S18O0 p w inside
  · subst k
    have same : P768L27686S19O0.box = b := Option.some.inj (sourceP768L27686S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0150.rowP768L27686S19O0 p w inside
  · subst k
    have same : P768L27686S20O0.box = b := Option.some.inj (sourceP768L27686S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0150.rowP768L27686S20O0 p w inside
  · subst k
    have same : P768L27686S21O0.box = b := Option.some.inj (sourceP768L27686S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0150.rowP768L27686S21O0 p w inside
  · subst k
    have same : P768L27686S22O0.box = b := Option.some.inj (sourceP768L27686S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0150.rowP768L27686S22O0 p w inside
  · subst k
    have same : P768L27688S1O0.box = b := Option.some.inj (sourceP768L27688S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0150.rowP768L27688S1O0 p w inside
  · subst k
    have same : P768L27688S2O0.box = b := Option.some.inj (sourceP768L27688S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0150.rowP768L27688S2O0 p w inside
  · subst k
    have same : P768L27688S3O0.box = b := Option.some.inj (sourceP768L27688S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0150.rowP768L27688S3O0 p w inside
  · subst k
    have same : P768L27688S4O0.box = b := Option.some.inj (sourceP768L27688S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0150.rowP768L27688S4O0 p w inside
  · subst k
    have same : P768L27688S5O0.box = b := Option.some.inj (sourceP768L27688S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0150.rowP768L27688S5O0 p w inside
  · subst k
    have same : P768L27688S6O0.box = b := Option.some.inj (sourceP768L27688S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0150.rowP768L27688S6O0 p w inside
  · subst k
    have same : P768L27688S7O0.box = b := Option.some.inj (sourceP768L27688S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0150.rowP768L27688S7O0 p w inside
  · subst k
    have same : P768L27688S8O0.box = b := Option.some.inj (sourceP768L27688S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0150.rowP768L27688S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0150
