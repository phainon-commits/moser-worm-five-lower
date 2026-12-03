import Cloud.Route.Crop.AppliedLinksPart0768Block0252
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0252
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,34552,5,0),P768L34552S5O0.box),((768,34552,7,0),P768L34552S7O0.box),((768,34613,1,0),P768L34613S1O0.box),((768,34613,4,0),P768L34613S4O0.box),((768,34613,7,0),P768L34613S7O0.box),((768,34613,8,0),P768L34613S8O0.box),((768,34613,9,0),P768L34613S9O0.box),((768,34613,12,0),P768L34613S12O0.box),((768,34613,14,0),P768L34613S14O0.box),((768,34613,15,0),P768L34613S15O0.box),((768,34613,18,0),P768L34613S18O0.box),((768,34613,19,0),P768L34613S19O0.box),((768,34613,20,0),P768L34613S20O0.box),((768,34613,21,0),P768L34613S21O0.box),((768,34617,9,0),P768L34617S9O0.box),((768,34624,3,0),P768L34624S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L34552S5O0 : source (768,34552,5,0) = some P768L34552S5O0.box := by decide +kernel
theorem sourceP768L34552S7O0 : source (768,34552,7,0) = some P768L34552S7O0.box := by decide +kernel
theorem sourceP768L34613S1O0 : source (768,34613,1,0) = some P768L34613S1O0.box := by decide +kernel
theorem sourceP768L34613S4O0 : source (768,34613,4,0) = some P768L34613S4O0.box := by decide +kernel
theorem sourceP768L34613S7O0 : source (768,34613,7,0) = some P768L34613S7O0.box := by decide +kernel
theorem sourceP768L34613S8O0 : source (768,34613,8,0) = some P768L34613S8O0.box := by decide +kernel
theorem sourceP768L34613S9O0 : source (768,34613,9,0) = some P768L34613S9O0.box := by decide +kernel
theorem sourceP768L34613S12O0 : source (768,34613,12,0) = some P768L34613S12O0.box := by decide +kernel
theorem sourceP768L34613S14O0 : source (768,34613,14,0) = some P768L34613S14O0.box := by decide +kernel
theorem sourceP768L34613S15O0 : source (768,34613,15,0) = some P768L34613S15O0.box := by decide +kernel
theorem sourceP768L34613S18O0 : source (768,34613,18,0) = some P768L34613S18O0.box := by decide +kernel
theorem sourceP768L34613S19O0 : source (768,34613,19,0) = some P768L34613S19O0.box := by decide +kernel
theorem sourceP768L34613S20O0 : source (768,34613,20,0) = some P768L34613S20O0.box := by decide +kernel
theorem sourceP768L34613S21O0 : source (768,34613,21,0) = some P768L34613S21O0.box := by decide +kernel
theorem sourceP768L34617S9O0 : source (768,34617,9,0) = some P768L34617S9O0.box := by decide +kernel
theorem sourceP768L34624S3O0 : source (768,34624,3,0) = some P768L34624S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,34552,5,0) ∨ k = (768,34552,7,0) ∨ k = (768,34613,1,0) ∨ k = (768,34613,4,0) ∨ k = (768,34613,7,0) ∨ k = (768,34613,8,0) ∨ k = (768,34613,9,0) ∨ k = (768,34613,12,0) ∨ k = (768,34613,14,0) ∨ k = (768,34613,15,0) ∨ k = (768,34613,18,0) ∨ k = (768,34613,19,0) ∨ k = (768,34613,20,0) ∨ k = (768,34613,21,0) ∨ k = (768,34617,9,0) ∨ k = (768,34624,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L34552S5O0.box = b := Option.some.inj (sourceP768L34552S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0252.rowP768L34552S5O0 p w inside
  · subst k
    have same : P768L34552S7O0.box = b := Option.some.inj (sourceP768L34552S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0252.rowP768L34552S7O0 p w inside
  · subst k
    have same : P768L34613S1O0.box = b := Option.some.inj (sourceP768L34613S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0252.rowP768L34613S1O0 p w inside
  · subst k
    have same : P768L34613S4O0.box = b := Option.some.inj (sourceP768L34613S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0252.rowP768L34613S4O0 p w inside
  · subst k
    have same : P768L34613S7O0.box = b := Option.some.inj (sourceP768L34613S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0252.rowP768L34613S7O0 p w inside
  · subst k
    have same : P768L34613S8O0.box = b := Option.some.inj (sourceP768L34613S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0252.rowP768L34613S8O0 p w inside
  · subst k
    have same : P768L34613S9O0.box = b := Option.some.inj (sourceP768L34613S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0252.rowP768L34613S9O0 p w inside
  · subst k
    have same : P768L34613S12O0.box = b := Option.some.inj (sourceP768L34613S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0252.rowP768L34613S12O0 p w inside
  · subst k
    have same : P768L34613S14O0.box = b := Option.some.inj (sourceP768L34613S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0252.rowP768L34613S14O0 p w inside
  · subst k
    have same : P768L34613S15O0.box = b := Option.some.inj (sourceP768L34613S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0252.rowP768L34613S15O0 p w inside
  · subst k
    have same : P768L34613S18O0.box = b := Option.some.inj (sourceP768L34613S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0252.rowP768L34613S18O0 p w inside
  · subst k
    have same : P768L34613S19O0.box = b := Option.some.inj (sourceP768L34613S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0252.rowP768L34613S19O0 p w inside
  · subst k
    have same : P768L34613S20O0.box = b := Option.some.inj (sourceP768L34613S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0252.rowP768L34613S20O0 p w inside
  · subst k
    have same : P768L34613S21O0.box = b := Option.some.inj (sourceP768L34613S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0252.rowP768L34613S21O0 p w inside
  · subst k
    have same : P768L34617S9O0.box = b := Option.some.inj (sourceP768L34617S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0252.rowP768L34617S9O0 p w inside
  · subst k
    have same : P768L34624S3O0.box = b := Option.some.inj (sourceP768L34624S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0252.rowP768L34624S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0252
