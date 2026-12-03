import Cloud.Route.Crop.AppliedLinksPart0768Block0289
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0289
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,35874,3,0),P768L35874S3O0.box),((768,35874,4,0),P768L35874S4O0.box),((768,35874,5,0),P768L35874S5O0.box),((768,35874,6,0),P768L35874S6O0.box),((768,35874,7,0),P768L35874S7O0.box),((768,35874,8,0),P768L35874S8O0.box),((768,35874,16,0),P768L35874S16O0.box),((768,35874,17,0),P768L35874S17O0.box),((768,35874,21,0),P768L35874S21O0.box),((768,35875,0,0),P768L35875S0O0.box),((768,35875,1,0),P768L35875S1O0.box),((768,35875,2,0),P768L35875S2O0.box),((768,35875,6,0),P768L35875S6O0.box),((768,35875,9,0),P768L35875S9O0.box),((768,35875,10,0),P768L35875S10O0.box),((768,35876,0,0),P768L35876S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L35874S3O0 : source (768,35874,3,0) = some P768L35874S3O0.box := by decide +kernel
theorem sourceP768L35874S4O0 : source (768,35874,4,0) = some P768L35874S4O0.box := by decide +kernel
theorem sourceP768L35874S5O0 : source (768,35874,5,0) = some P768L35874S5O0.box := by decide +kernel
theorem sourceP768L35874S6O0 : source (768,35874,6,0) = some P768L35874S6O0.box := by decide +kernel
theorem sourceP768L35874S7O0 : source (768,35874,7,0) = some P768L35874S7O0.box := by decide +kernel
theorem sourceP768L35874S8O0 : source (768,35874,8,0) = some P768L35874S8O0.box := by decide +kernel
theorem sourceP768L35874S16O0 : source (768,35874,16,0) = some P768L35874S16O0.box := by decide +kernel
theorem sourceP768L35874S17O0 : source (768,35874,17,0) = some P768L35874S17O0.box := by decide +kernel
theorem sourceP768L35874S21O0 : source (768,35874,21,0) = some P768L35874S21O0.box := by decide +kernel
theorem sourceP768L35875S0O0 : source (768,35875,0,0) = some P768L35875S0O0.box := by decide +kernel
theorem sourceP768L35875S1O0 : source (768,35875,1,0) = some P768L35875S1O0.box := by decide +kernel
theorem sourceP768L35875S2O0 : source (768,35875,2,0) = some P768L35875S2O0.box := by decide +kernel
theorem sourceP768L35875S6O0 : source (768,35875,6,0) = some P768L35875S6O0.box := by decide +kernel
theorem sourceP768L35875S9O0 : source (768,35875,9,0) = some P768L35875S9O0.box := by decide +kernel
theorem sourceP768L35875S10O0 : source (768,35875,10,0) = some P768L35875S10O0.box := by decide +kernel
theorem sourceP768L35876S0O0 : source (768,35876,0,0) = some P768L35876S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,35874,3,0) ∨ k = (768,35874,4,0) ∨ k = (768,35874,5,0) ∨ k = (768,35874,6,0) ∨ k = (768,35874,7,0) ∨ k = (768,35874,8,0) ∨ k = (768,35874,16,0) ∨ k = (768,35874,17,0) ∨ k = (768,35874,21,0) ∨ k = (768,35875,0,0) ∨ k = (768,35875,1,0) ∨ k = (768,35875,2,0) ∨ k = (768,35875,6,0) ∨ k = (768,35875,9,0) ∨ k = (768,35875,10,0) ∨ k = (768,35876,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L35874S3O0.box = b := Option.some.inj (sourceP768L35874S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0289.rowP768L35874S3O0 p w inside
  · subst k
    have same : P768L35874S4O0.box = b := Option.some.inj (sourceP768L35874S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0289.rowP768L35874S4O0 p w inside
  · subst k
    have same : P768L35874S5O0.box = b := Option.some.inj (sourceP768L35874S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0289.rowP768L35874S5O0 p w inside
  · subst k
    have same : P768L35874S6O0.box = b := Option.some.inj (sourceP768L35874S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0289.rowP768L35874S6O0 p w inside
  · subst k
    have same : P768L35874S7O0.box = b := Option.some.inj (sourceP768L35874S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0289.rowP768L35874S7O0 p w inside
  · subst k
    have same : P768L35874S8O0.box = b := Option.some.inj (sourceP768L35874S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0289.rowP768L35874S8O0 p w inside
  · subst k
    have same : P768L35874S16O0.box = b := Option.some.inj (sourceP768L35874S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0289.rowP768L35874S16O0 p w inside
  · subst k
    have same : P768L35874S17O0.box = b := Option.some.inj (sourceP768L35874S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0289.rowP768L35874S17O0 p w inside
  · subst k
    have same : P768L35874S21O0.box = b := Option.some.inj (sourceP768L35874S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0289.rowP768L35874S21O0 p w inside
  · subst k
    have same : P768L35875S0O0.box = b := Option.some.inj (sourceP768L35875S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0289.rowP768L35875S0O0 p w inside
  · subst k
    have same : P768L35875S1O0.box = b := Option.some.inj (sourceP768L35875S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0289.rowP768L35875S1O0 p w inside
  · subst k
    have same : P768L35875S2O0.box = b := Option.some.inj (sourceP768L35875S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0289.rowP768L35875S2O0 p w inside
  · subst k
    have same : P768L35875S6O0.box = b := Option.some.inj (sourceP768L35875S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0289.rowP768L35875S6O0 p w inside
  · subst k
    have same : P768L35875S9O0.box = b := Option.some.inj (sourceP768L35875S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0289.rowP768L35875S9O0 p w inside
  · subst k
    have same : P768L35875S10O0.box = b := Option.some.inj (sourceP768L35875S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0289.rowP768L35875S10O0 p w inside
  · subst k
    have same : P768L35876S0O0.box = b := Option.some.inj (sourceP768L35876S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0289.rowP768L35876S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0289
