import Cloud.Route.Crop.AppliedLinksPart0783Block0041
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0041
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,4948,3,0),P783L4948S3O0.box),((783,4948,4,0),P783L4948S4O0.box),((783,4948,5,0),P783L4948S5O0.box),((783,4948,9,0),P783L4948S9O0.box),((783,4948,10,0),P783L4948S10O0.box),((783,4948,15,0),P783L4948S15O0.box),((783,4948,16,0),P783L4948S16O0.box),((783,4948,21,0),P783L4948S21O0.box),((783,4948,22,0),P783L4948S22O0.box),((783,4948,34,0),P783L4948S34O0.box),((783,4948,35,0),P783L4948S35O0.box),((783,4948,36,0),P783L4948S36O0.box),((783,4948,37,0),P783L4948S37O0.box),((783,4948,38,0),P783L4948S38O0.box),((783,4963,0,0),P783L4963S0O0.box),((783,4963,1,0),P783L4963S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L4948S3O0 : source (783,4948,3,0) = some P783L4948S3O0.box := by decide +kernel
theorem sourceP783L4948S4O0 : source (783,4948,4,0) = some P783L4948S4O0.box := by decide +kernel
theorem sourceP783L4948S5O0 : source (783,4948,5,0) = some P783L4948S5O0.box := by decide +kernel
theorem sourceP783L4948S9O0 : source (783,4948,9,0) = some P783L4948S9O0.box := by decide +kernel
theorem sourceP783L4948S10O0 : source (783,4948,10,0) = some P783L4948S10O0.box := by decide +kernel
theorem sourceP783L4948S15O0 : source (783,4948,15,0) = some P783L4948S15O0.box := by decide +kernel
theorem sourceP783L4948S16O0 : source (783,4948,16,0) = some P783L4948S16O0.box := by decide +kernel
theorem sourceP783L4948S21O0 : source (783,4948,21,0) = some P783L4948S21O0.box := by decide +kernel
theorem sourceP783L4948S22O0 : source (783,4948,22,0) = some P783L4948S22O0.box := by decide +kernel
theorem sourceP783L4948S34O0 : source (783,4948,34,0) = some P783L4948S34O0.box := by decide +kernel
theorem sourceP783L4948S35O0 : source (783,4948,35,0) = some P783L4948S35O0.box := by decide +kernel
theorem sourceP783L4948S36O0 : source (783,4948,36,0) = some P783L4948S36O0.box := by decide +kernel
theorem sourceP783L4948S37O0 : source (783,4948,37,0) = some P783L4948S37O0.box := by decide +kernel
theorem sourceP783L4948S38O0 : source (783,4948,38,0) = some P783L4948S38O0.box := by decide +kernel
theorem sourceP783L4963S0O0 : source (783,4963,0,0) = some P783L4963S0O0.box := by decide +kernel
theorem sourceP783L4963S1O0 : source (783,4963,1,0) = some P783L4963S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,4948,3,0) ∨ k = (783,4948,4,0) ∨ k = (783,4948,5,0) ∨ k = (783,4948,9,0) ∨ k = (783,4948,10,0) ∨ k = (783,4948,15,0) ∨ k = (783,4948,16,0) ∨ k = (783,4948,21,0) ∨ k = (783,4948,22,0) ∨ k = (783,4948,34,0) ∨ k = (783,4948,35,0) ∨ k = (783,4948,36,0) ∨ k = (783,4948,37,0) ∨ k = (783,4948,38,0) ∨ k = (783,4963,0,0) ∨ k = (783,4963,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L4948S3O0.box = b := Option.some.inj (sourceP783L4948S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0041.rowP783L4948S3O0 p w inside
  · subst k
    have same : P783L4948S4O0.box = b := Option.some.inj (sourceP783L4948S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0041.rowP783L4948S4O0 p w inside
  · subst k
    have same : P783L4948S5O0.box = b := Option.some.inj (sourceP783L4948S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0041.rowP783L4948S5O0 p w inside
  · subst k
    have same : P783L4948S9O0.box = b := Option.some.inj (sourceP783L4948S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0041.rowP783L4948S9O0 p w inside
  · subst k
    have same : P783L4948S10O0.box = b := Option.some.inj (sourceP783L4948S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0041.rowP783L4948S10O0 p w inside
  · subst k
    have same : P783L4948S15O0.box = b := Option.some.inj (sourceP783L4948S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0041.rowP783L4948S15O0 p w inside
  · subst k
    have same : P783L4948S16O0.box = b := Option.some.inj (sourceP783L4948S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0041.rowP783L4948S16O0 p w inside
  · subst k
    have same : P783L4948S21O0.box = b := Option.some.inj (sourceP783L4948S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0041.rowP783L4948S21O0 p w inside
  · subst k
    have same : P783L4948S22O0.box = b := Option.some.inj (sourceP783L4948S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0041.rowP783L4948S22O0 p w inside
  · subst k
    have same : P783L4948S34O0.box = b := Option.some.inj (sourceP783L4948S34O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0041.rowP783L4948S34O0 p w inside
  · subst k
    have same : P783L4948S35O0.box = b := Option.some.inj (sourceP783L4948S35O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0041.rowP783L4948S35O0 p w inside
  · subst k
    have same : P783L4948S36O0.box = b := Option.some.inj (sourceP783L4948S36O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0041.rowP783L4948S36O0 p w inside
  · subst k
    have same : P783L4948S37O0.box = b := Option.some.inj (sourceP783L4948S37O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0041.rowP783L4948S37O0 p w inside
  · subst k
    have same : P783L4948S38O0.box = b := Option.some.inj (sourceP783L4948S38O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0041.rowP783L4948S38O0 p w inside
  · subst k
    have same : P783L4963S0O0.box = b := Option.some.inj (sourceP783L4963S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0041.rowP783L4963S0O0 p w inside
  · subst k
    have same : P783L4963S1O0.box = b := Option.some.inj (sourceP783L4963S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0041.rowP783L4963S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0041
