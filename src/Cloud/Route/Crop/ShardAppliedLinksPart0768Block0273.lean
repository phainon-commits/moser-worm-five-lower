import Cloud.Route.Crop.AppliedLinksPart0768Block0273
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0273
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,34884,20,0),P768L34884S20O0.box),((768,34885,1,0),P768L34885S1O0.box),((768,34885,2,0),P768L34885S2O0.box),((768,34885,3,0),P768L34885S3O0.box),((768,34885,4,0),P768L34885S4O0.box),((768,34885,5,0),P768L34885S5O0.box),((768,34885,6,0),P768L34885S6O0.box),((768,34885,7,0),P768L34885S7O0.box),((768,34885,9,0),P768L34885S9O0.box),((768,34885,10,0),P768L34885S10O0.box),((768,34885,11,0),P768L34885S11O0.box),((768,34885,18,0),P768L34885S18O0.box),((768,34885,19,0),P768L34885S19O0.box),((768,34885,20,0),P768L34885S20O0.box),((768,34885,21,0),P768L34885S21O0.box),((768,34885,22,0),P768L34885S22O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L34884S20O0 : source (768,34884,20,0) = some P768L34884S20O0.box := by decide +kernel
theorem sourceP768L34885S1O0 : source (768,34885,1,0) = some P768L34885S1O0.box := by decide +kernel
theorem sourceP768L34885S2O0 : source (768,34885,2,0) = some P768L34885S2O0.box := by decide +kernel
theorem sourceP768L34885S3O0 : source (768,34885,3,0) = some P768L34885S3O0.box := by decide +kernel
theorem sourceP768L34885S4O0 : source (768,34885,4,0) = some P768L34885S4O0.box := by decide +kernel
theorem sourceP768L34885S5O0 : source (768,34885,5,0) = some P768L34885S5O0.box := by decide +kernel
theorem sourceP768L34885S6O0 : source (768,34885,6,0) = some P768L34885S6O0.box := by decide +kernel
theorem sourceP768L34885S7O0 : source (768,34885,7,0) = some P768L34885S7O0.box := by decide +kernel
theorem sourceP768L34885S9O0 : source (768,34885,9,0) = some P768L34885S9O0.box := by decide +kernel
theorem sourceP768L34885S10O0 : source (768,34885,10,0) = some P768L34885S10O0.box := by decide +kernel
theorem sourceP768L34885S11O0 : source (768,34885,11,0) = some P768L34885S11O0.box := by decide +kernel
theorem sourceP768L34885S18O0 : source (768,34885,18,0) = some P768L34885S18O0.box := by decide +kernel
theorem sourceP768L34885S19O0 : source (768,34885,19,0) = some P768L34885S19O0.box := by decide +kernel
theorem sourceP768L34885S20O0 : source (768,34885,20,0) = some P768L34885S20O0.box := by decide +kernel
theorem sourceP768L34885S21O0 : source (768,34885,21,0) = some P768L34885S21O0.box := by decide +kernel
theorem sourceP768L34885S22O0 : source (768,34885,22,0) = some P768L34885S22O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,34884,20,0) ∨ k = (768,34885,1,0) ∨ k = (768,34885,2,0) ∨ k = (768,34885,3,0) ∨ k = (768,34885,4,0) ∨ k = (768,34885,5,0) ∨ k = (768,34885,6,0) ∨ k = (768,34885,7,0) ∨ k = (768,34885,9,0) ∨ k = (768,34885,10,0) ∨ k = (768,34885,11,0) ∨ k = (768,34885,18,0) ∨ k = (768,34885,19,0) ∨ k = (768,34885,20,0) ∨ k = (768,34885,21,0) ∨ k = (768,34885,22,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L34884S20O0.box = b := Option.some.inj (sourceP768L34884S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0273.rowP768L34884S20O0 p w inside
  · subst k
    have same : P768L34885S1O0.box = b := Option.some.inj (sourceP768L34885S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0273.rowP768L34885S1O0 p w inside
  · subst k
    have same : P768L34885S2O0.box = b := Option.some.inj (sourceP768L34885S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0273.rowP768L34885S2O0 p w inside
  · subst k
    have same : P768L34885S3O0.box = b := Option.some.inj (sourceP768L34885S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0273.rowP768L34885S3O0 p w inside
  · subst k
    have same : P768L34885S4O0.box = b := Option.some.inj (sourceP768L34885S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0273.rowP768L34885S4O0 p w inside
  · subst k
    have same : P768L34885S5O0.box = b := Option.some.inj (sourceP768L34885S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0273.rowP768L34885S5O0 p w inside
  · subst k
    have same : P768L34885S6O0.box = b := Option.some.inj (sourceP768L34885S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0273.rowP768L34885S6O0 p w inside
  · subst k
    have same : P768L34885S7O0.box = b := Option.some.inj (sourceP768L34885S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0273.rowP768L34885S7O0 p w inside
  · subst k
    have same : P768L34885S9O0.box = b := Option.some.inj (sourceP768L34885S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0273.rowP768L34885S9O0 p w inside
  · subst k
    have same : P768L34885S10O0.box = b := Option.some.inj (sourceP768L34885S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0273.rowP768L34885S10O0 p w inside
  · subst k
    have same : P768L34885S11O0.box = b := Option.some.inj (sourceP768L34885S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0273.rowP768L34885S11O0 p w inside
  · subst k
    have same : P768L34885S18O0.box = b := Option.some.inj (sourceP768L34885S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0273.rowP768L34885S18O0 p w inside
  · subst k
    have same : P768L34885S19O0.box = b := Option.some.inj (sourceP768L34885S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0273.rowP768L34885S19O0 p w inside
  · subst k
    have same : P768L34885S20O0.box = b := Option.some.inj (sourceP768L34885S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0273.rowP768L34885S20O0 p w inside
  · subst k
    have same : P768L34885S21O0.box = b := Option.some.inj (sourceP768L34885S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0273.rowP768L34885S21O0 p w inside
  · subst k
    have same : P768L34885S22O0.box = b := Option.some.inj (sourceP768L34885S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0273.rowP768L34885S22O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0273
