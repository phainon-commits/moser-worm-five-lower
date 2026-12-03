import Cloud.Route.Crop.AppliedLinksPart0768Block0158
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0158
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27710,15,0),P768L27710S15O0.box),((768,27710,16,0),P768L27710S16O0.box),((768,27710,18,0),P768L27710S18O0.box),((768,27710,19,0),P768L27710S19O0.box),((768,27727,7,0),P768L27727S7O0.box),((768,27731,2,0),P768L27731S2O0.box),((768,27734,5,0),P768L27734S5O0.box),((768,27734,7,0),P768L27734S7O0.box),((768,27734,8,0),P768L27734S8O0.box),((768,27734,15,0),P768L27734S15O0.box),((768,27734,21,0),P768L27734S21O0.box),((768,27734,23,0),P768L27734S23O0.box),((768,27734,36,0),P768L27734S36O0.box),((768,27734,47,0),P768L27734S47O0.box),((768,27734,49,0),P768L27734S49O0.box),((768,27738,0,0),P768L27738S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27710S15O0 : source (768,27710,15,0) = some P768L27710S15O0.box := by decide +kernel
theorem sourceP768L27710S16O0 : source (768,27710,16,0) = some P768L27710S16O0.box := by decide +kernel
theorem sourceP768L27710S18O0 : source (768,27710,18,0) = some P768L27710S18O0.box := by decide +kernel
theorem sourceP768L27710S19O0 : source (768,27710,19,0) = some P768L27710S19O0.box := by decide +kernel
theorem sourceP768L27727S7O0 : source (768,27727,7,0) = some P768L27727S7O0.box := by decide +kernel
theorem sourceP768L27731S2O0 : source (768,27731,2,0) = some P768L27731S2O0.box := by decide +kernel
theorem sourceP768L27734S5O0 : source (768,27734,5,0) = some P768L27734S5O0.box := by decide +kernel
theorem sourceP768L27734S7O0 : source (768,27734,7,0) = some P768L27734S7O0.box := by decide +kernel
theorem sourceP768L27734S8O0 : source (768,27734,8,0) = some P768L27734S8O0.box := by decide +kernel
theorem sourceP768L27734S15O0 : source (768,27734,15,0) = some P768L27734S15O0.box := by decide +kernel
theorem sourceP768L27734S21O0 : source (768,27734,21,0) = some P768L27734S21O0.box := by decide +kernel
theorem sourceP768L27734S23O0 : source (768,27734,23,0) = some P768L27734S23O0.box := by decide +kernel
theorem sourceP768L27734S36O0 : source (768,27734,36,0) = some P768L27734S36O0.box := by decide +kernel
theorem sourceP768L27734S47O0 : source (768,27734,47,0) = some P768L27734S47O0.box := by decide +kernel
theorem sourceP768L27734S49O0 : source (768,27734,49,0) = some P768L27734S49O0.box := by decide +kernel
theorem sourceP768L27738S0O0 : source (768,27738,0,0) = some P768L27738S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27710,15,0) ∨ k = (768,27710,16,0) ∨ k = (768,27710,18,0) ∨ k = (768,27710,19,0) ∨ k = (768,27727,7,0) ∨ k = (768,27731,2,0) ∨ k = (768,27734,5,0) ∨ k = (768,27734,7,0) ∨ k = (768,27734,8,0) ∨ k = (768,27734,15,0) ∨ k = (768,27734,21,0) ∨ k = (768,27734,23,0) ∨ k = (768,27734,36,0) ∨ k = (768,27734,47,0) ∨ k = (768,27734,49,0) ∨ k = (768,27738,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27710S15O0.box = b := Option.some.inj (sourceP768L27710S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0158.rowP768L27710S15O0 p w inside
  · subst k
    have same : P768L27710S16O0.box = b := Option.some.inj (sourceP768L27710S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0158.rowP768L27710S16O0 p w inside
  · subst k
    have same : P768L27710S18O0.box = b := Option.some.inj (sourceP768L27710S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0158.rowP768L27710S18O0 p w inside
  · subst k
    have same : P768L27710S19O0.box = b := Option.some.inj (sourceP768L27710S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0158.rowP768L27710S19O0 p w inside
  · subst k
    have same : P768L27727S7O0.box = b := Option.some.inj (sourceP768L27727S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0158.rowP768L27727S7O0 p w inside
  · subst k
    have same : P768L27731S2O0.box = b := Option.some.inj (sourceP768L27731S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0158.rowP768L27731S2O0 p w inside
  · subst k
    have same : P768L27734S5O0.box = b := Option.some.inj (sourceP768L27734S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0158.rowP768L27734S5O0 p w inside
  · subst k
    have same : P768L27734S7O0.box = b := Option.some.inj (sourceP768L27734S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0158.rowP768L27734S7O0 p w inside
  · subst k
    have same : P768L27734S8O0.box = b := Option.some.inj (sourceP768L27734S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0158.rowP768L27734S8O0 p w inside
  · subst k
    have same : P768L27734S15O0.box = b := Option.some.inj (sourceP768L27734S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0158.rowP768L27734S15O0 p w inside
  · subst k
    have same : P768L27734S21O0.box = b := Option.some.inj (sourceP768L27734S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0158.rowP768L27734S21O0 p w inside
  · subst k
    have same : P768L27734S23O0.box = b := Option.some.inj (sourceP768L27734S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0158.rowP768L27734S23O0 p w inside
  · subst k
    have same : P768L27734S36O0.box = b := Option.some.inj (sourceP768L27734S36O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0158.rowP768L27734S36O0 p w inside
  · subst k
    have same : P768L27734S47O0.box = b := Option.some.inj (sourceP768L27734S47O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0158.rowP768L27734S47O0 p w inside
  · subst k
    have same : P768L27734S49O0.box = b := Option.some.inj (sourceP768L27734S49O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0158.rowP768L27734S49O0 p w inside
  · subst k
    have same : P768L27738S0O0.box = b := Option.some.inj (sourceP768L27738S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0158.rowP768L27738S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0158
