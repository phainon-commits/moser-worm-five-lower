import Cloud.Route.Crop.AppliedLinksPart0768Block0056
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0056
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,26161,6,0),P768L26161S6O0.box),((768,26161,7,0),P768L26161S7O0.box),((768,26161,8,0),P768L26161S8O0.box),((768,26167,4,0),P768L26167S4O0.box),((768,26167,5,0),P768L26167S5O0.box),((768,26167,6,0),P768L26167S6O0.box),((768,26167,7,0),P768L26167S7O0.box),((768,26167,11,0),P768L26167S11O0.box),((768,26167,20,0),P768L26167S20O0.box),((768,26167,21,0),P768L26167S21O0.box),((768,26173,0,0),P768L26173S0O0.box),((768,26173,1,0),P768L26173S1O0.box),((768,26173,3,0),P768L26173S3O0.box),((768,26173,4,0),P768L26173S4O0.box),((768,26173,7,0),P768L26173S7O0.box),((768,26173,8,0),P768L26173S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L26161S6O0 : source (768,26161,6,0) = some P768L26161S6O0.box := by decide +kernel
theorem sourceP768L26161S7O0 : source (768,26161,7,0) = some P768L26161S7O0.box := by decide +kernel
theorem sourceP768L26161S8O0 : source (768,26161,8,0) = some P768L26161S8O0.box := by decide +kernel
theorem sourceP768L26167S4O0 : source (768,26167,4,0) = some P768L26167S4O0.box := by decide +kernel
theorem sourceP768L26167S5O0 : source (768,26167,5,0) = some P768L26167S5O0.box := by decide +kernel
theorem sourceP768L26167S6O0 : source (768,26167,6,0) = some P768L26167S6O0.box := by decide +kernel
theorem sourceP768L26167S7O0 : source (768,26167,7,0) = some P768L26167S7O0.box := by decide +kernel
theorem sourceP768L26167S11O0 : source (768,26167,11,0) = some P768L26167S11O0.box := by decide +kernel
theorem sourceP768L26167S20O0 : source (768,26167,20,0) = some P768L26167S20O0.box := by decide +kernel
theorem sourceP768L26167S21O0 : source (768,26167,21,0) = some P768L26167S21O0.box := by decide +kernel
theorem sourceP768L26173S0O0 : source (768,26173,0,0) = some P768L26173S0O0.box := by decide +kernel
theorem sourceP768L26173S1O0 : source (768,26173,1,0) = some P768L26173S1O0.box := by decide +kernel
theorem sourceP768L26173S3O0 : source (768,26173,3,0) = some P768L26173S3O0.box := by decide +kernel
theorem sourceP768L26173S4O0 : source (768,26173,4,0) = some P768L26173S4O0.box := by decide +kernel
theorem sourceP768L26173S7O0 : source (768,26173,7,0) = some P768L26173S7O0.box := by decide +kernel
theorem sourceP768L26173S8O0 : source (768,26173,8,0) = some P768L26173S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,26161,6,0) ∨ k = (768,26161,7,0) ∨ k = (768,26161,8,0) ∨ k = (768,26167,4,0) ∨ k = (768,26167,5,0) ∨ k = (768,26167,6,0) ∨ k = (768,26167,7,0) ∨ k = (768,26167,11,0) ∨ k = (768,26167,20,0) ∨ k = (768,26167,21,0) ∨ k = (768,26173,0,0) ∨ k = (768,26173,1,0) ∨ k = (768,26173,3,0) ∨ k = (768,26173,4,0) ∨ k = (768,26173,7,0) ∨ k = (768,26173,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L26161S6O0.box = b := Option.some.inj (sourceP768L26161S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0056.rowP768L26161S6O0 p w inside
  · subst k
    have same : P768L26161S7O0.box = b := Option.some.inj (sourceP768L26161S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0056.rowP768L26161S7O0 p w inside
  · subst k
    have same : P768L26161S8O0.box = b := Option.some.inj (sourceP768L26161S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0056.rowP768L26161S8O0 p w inside
  · subst k
    have same : P768L26167S4O0.box = b := Option.some.inj (sourceP768L26167S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0056.rowP768L26167S4O0 p w inside
  · subst k
    have same : P768L26167S5O0.box = b := Option.some.inj (sourceP768L26167S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0056.rowP768L26167S5O0 p w inside
  · subst k
    have same : P768L26167S6O0.box = b := Option.some.inj (sourceP768L26167S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0056.rowP768L26167S6O0 p w inside
  · subst k
    have same : P768L26167S7O0.box = b := Option.some.inj (sourceP768L26167S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0056.rowP768L26167S7O0 p w inside
  · subst k
    have same : P768L26167S11O0.box = b := Option.some.inj (sourceP768L26167S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0056.rowP768L26167S11O0 p w inside
  · subst k
    have same : P768L26167S20O0.box = b := Option.some.inj (sourceP768L26167S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0056.rowP768L26167S20O0 p w inside
  · subst k
    have same : P768L26167S21O0.box = b := Option.some.inj (sourceP768L26167S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0056.rowP768L26167S21O0 p w inside
  · subst k
    have same : P768L26173S0O0.box = b := Option.some.inj (sourceP768L26173S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0056.rowP768L26173S0O0 p w inside
  · subst k
    have same : P768L26173S1O0.box = b := Option.some.inj (sourceP768L26173S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0056.rowP768L26173S1O0 p w inside
  · subst k
    have same : P768L26173S3O0.box = b := Option.some.inj (sourceP768L26173S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0056.rowP768L26173S3O0 p w inside
  · subst k
    have same : P768L26173S4O0.box = b := Option.some.inj (sourceP768L26173S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0056.rowP768L26173S4O0 p w inside
  · subst k
    have same : P768L26173S7O0.box = b := Option.some.inj (sourceP768L26173S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0056.rowP768L26173S7O0 p w inside
  · subst k
    have same : P768L26173S8O0.box = b := Option.some.inj (sourceP768L26173S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0056.rowP768L26173S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0056
