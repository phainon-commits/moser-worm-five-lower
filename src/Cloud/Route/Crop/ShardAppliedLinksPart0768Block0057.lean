import Cloud.Route.Crop.AppliedLinksPart0768Block0057
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0057
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,26173,9,0),P768L26173S9O0.box),((768,26173,11,0),P768L26173S11O0.box),((768,26173,14,0),P768L26173S14O0.box),((768,26173,15,0),P768L26173S15O0.box),((768,26175,0,0),P768L26175S0O0.box),((768,26175,5,0),P768L26175S5O0.box),((768,26175,11,0),P768L26175S11O0.box),((768,26175,15,0),P768L26175S15O0.box),((768,26177,1,0),P768L26177S1O0.box),((768,26177,2,0),P768L26177S2O0.box),((768,26177,20,0),P768L26177S20O0.box),((768,26177,21,0),P768L26177S21O0.box),((768,26181,1,0),P768L26181S1O0.box),((768,26181,2,0),P768L26181S2O0.box),((768,26181,3,0),P768L26181S3O0.box),((768,26181,14,0),P768L26181S14O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L26173S9O0 : source (768,26173,9,0) = some P768L26173S9O0.box := by decide +kernel
theorem sourceP768L26173S11O0 : source (768,26173,11,0) = some P768L26173S11O0.box := by decide +kernel
theorem sourceP768L26173S14O0 : source (768,26173,14,0) = some P768L26173S14O0.box := by decide +kernel
theorem sourceP768L26173S15O0 : source (768,26173,15,0) = some P768L26173S15O0.box := by decide +kernel
theorem sourceP768L26175S0O0 : source (768,26175,0,0) = some P768L26175S0O0.box := by decide +kernel
theorem sourceP768L26175S5O0 : source (768,26175,5,0) = some P768L26175S5O0.box := by decide +kernel
theorem sourceP768L26175S11O0 : source (768,26175,11,0) = some P768L26175S11O0.box := by decide +kernel
theorem sourceP768L26175S15O0 : source (768,26175,15,0) = some P768L26175S15O0.box := by decide +kernel
theorem sourceP768L26177S1O0 : source (768,26177,1,0) = some P768L26177S1O0.box := by decide +kernel
theorem sourceP768L26177S2O0 : source (768,26177,2,0) = some P768L26177S2O0.box := by decide +kernel
theorem sourceP768L26177S20O0 : source (768,26177,20,0) = some P768L26177S20O0.box := by decide +kernel
theorem sourceP768L26177S21O0 : source (768,26177,21,0) = some P768L26177S21O0.box := by decide +kernel
theorem sourceP768L26181S1O0 : source (768,26181,1,0) = some P768L26181S1O0.box := by decide +kernel
theorem sourceP768L26181S2O0 : source (768,26181,2,0) = some P768L26181S2O0.box := by decide +kernel
theorem sourceP768L26181S3O0 : source (768,26181,3,0) = some P768L26181S3O0.box := by decide +kernel
theorem sourceP768L26181S14O0 : source (768,26181,14,0) = some P768L26181S14O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,26173,9,0) ∨ k = (768,26173,11,0) ∨ k = (768,26173,14,0) ∨ k = (768,26173,15,0) ∨ k = (768,26175,0,0) ∨ k = (768,26175,5,0) ∨ k = (768,26175,11,0) ∨ k = (768,26175,15,0) ∨ k = (768,26177,1,0) ∨ k = (768,26177,2,0) ∨ k = (768,26177,20,0) ∨ k = (768,26177,21,0) ∨ k = (768,26181,1,0) ∨ k = (768,26181,2,0) ∨ k = (768,26181,3,0) ∨ k = (768,26181,14,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L26173S9O0.box = b := Option.some.inj (sourceP768L26173S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0057.rowP768L26173S9O0 p w inside
  · subst k
    have same : P768L26173S11O0.box = b := Option.some.inj (sourceP768L26173S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0057.rowP768L26173S11O0 p w inside
  · subst k
    have same : P768L26173S14O0.box = b := Option.some.inj (sourceP768L26173S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0057.rowP768L26173S14O0 p w inside
  · subst k
    have same : P768L26173S15O0.box = b := Option.some.inj (sourceP768L26173S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0057.rowP768L26173S15O0 p w inside
  · subst k
    have same : P768L26175S0O0.box = b := Option.some.inj (sourceP768L26175S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0057.rowP768L26175S0O0 p w inside
  · subst k
    have same : P768L26175S5O0.box = b := Option.some.inj (sourceP768L26175S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0057.rowP768L26175S5O0 p w inside
  · subst k
    have same : P768L26175S11O0.box = b := Option.some.inj (sourceP768L26175S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0057.rowP768L26175S11O0 p w inside
  · subst k
    have same : P768L26175S15O0.box = b := Option.some.inj (sourceP768L26175S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0057.rowP768L26175S15O0 p w inside
  · subst k
    have same : P768L26177S1O0.box = b := Option.some.inj (sourceP768L26177S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0057.rowP768L26177S1O0 p w inside
  · subst k
    have same : P768L26177S2O0.box = b := Option.some.inj (sourceP768L26177S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0057.rowP768L26177S2O0 p w inside
  · subst k
    have same : P768L26177S20O0.box = b := Option.some.inj (sourceP768L26177S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0057.rowP768L26177S20O0 p w inside
  · subst k
    have same : P768L26177S21O0.box = b := Option.some.inj (sourceP768L26177S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0057.rowP768L26177S21O0 p w inside
  · subst k
    have same : P768L26181S1O0.box = b := Option.some.inj (sourceP768L26181S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0057.rowP768L26181S1O0 p w inside
  · subst k
    have same : P768L26181S2O0.box = b := Option.some.inj (sourceP768L26181S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0057.rowP768L26181S2O0 p w inside
  · subst k
    have same : P768L26181S3O0.box = b := Option.some.inj (sourceP768L26181S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0057.rowP768L26181S3O0 p w inside
  · subst k
    have same : P768L26181S14O0.box = b := Option.some.inj (sourceP768L26181S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0057.rowP768L26181S14O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0057
