import Cloud.Route.Crop.AppliedLinksPart0768Block0288
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0288
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,35836,6,0),P768L35836S6O0.box),((768,35836,9,0),P768L35836S9O0.box),((768,35838,4,0),P768L35838S4O0.box),((768,35838,6,0),P768L35838S6O0.box),((768,35838,8,0),P768L35838S8O0.box),((768,35849,39,0),P768L35849S39O0.box),((768,35849,41,0),P768L35849S41O0.box),((768,35849,43,0),P768L35849S43O0.box),((768,35849,44,0),P768L35849S44O0.box),((768,35868,8,0),P768L35868S8O0.box),((768,35869,8,0),P768L35869S8O0.box),((768,35873,7,0),P768L35873S7O0.box),((768,35873,8,0),P768L35873S8O0.box),((768,35873,13,0),P768L35873S13O0.box),((768,35873,14,0),P768L35873S14O0.box),((768,35874,2,0),P768L35874S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L35836S6O0 : source (768,35836,6,0) = some P768L35836S6O0.box := by decide +kernel
theorem sourceP768L35836S9O0 : source (768,35836,9,0) = some P768L35836S9O0.box := by decide +kernel
theorem sourceP768L35838S4O0 : source (768,35838,4,0) = some P768L35838S4O0.box := by decide +kernel
theorem sourceP768L35838S6O0 : source (768,35838,6,0) = some P768L35838S6O0.box := by decide +kernel
theorem sourceP768L35838S8O0 : source (768,35838,8,0) = some P768L35838S8O0.box := by decide +kernel
theorem sourceP768L35849S39O0 : source (768,35849,39,0) = some P768L35849S39O0.box := by decide +kernel
theorem sourceP768L35849S41O0 : source (768,35849,41,0) = some P768L35849S41O0.box := by decide +kernel
theorem sourceP768L35849S43O0 : source (768,35849,43,0) = some P768L35849S43O0.box := by decide +kernel
theorem sourceP768L35849S44O0 : source (768,35849,44,0) = some P768L35849S44O0.box := by decide +kernel
theorem sourceP768L35868S8O0 : source (768,35868,8,0) = some P768L35868S8O0.box := by decide +kernel
theorem sourceP768L35869S8O0 : source (768,35869,8,0) = some P768L35869S8O0.box := by decide +kernel
theorem sourceP768L35873S7O0 : source (768,35873,7,0) = some P768L35873S7O0.box := by decide +kernel
theorem sourceP768L35873S8O0 : source (768,35873,8,0) = some P768L35873S8O0.box := by decide +kernel
theorem sourceP768L35873S13O0 : source (768,35873,13,0) = some P768L35873S13O0.box := by decide +kernel
theorem sourceP768L35873S14O0 : source (768,35873,14,0) = some P768L35873S14O0.box := by decide +kernel
theorem sourceP768L35874S2O0 : source (768,35874,2,0) = some P768L35874S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,35836,6,0) ∨ k = (768,35836,9,0) ∨ k = (768,35838,4,0) ∨ k = (768,35838,6,0) ∨ k = (768,35838,8,0) ∨ k = (768,35849,39,0) ∨ k = (768,35849,41,0) ∨ k = (768,35849,43,0) ∨ k = (768,35849,44,0) ∨ k = (768,35868,8,0) ∨ k = (768,35869,8,0) ∨ k = (768,35873,7,0) ∨ k = (768,35873,8,0) ∨ k = (768,35873,13,0) ∨ k = (768,35873,14,0) ∨ k = (768,35874,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L35836S6O0.box = b := Option.some.inj (sourceP768L35836S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0288.rowP768L35836S6O0 p w inside
  · subst k
    have same : P768L35836S9O0.box = b := Option.some.inj (sourceP768L35836S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0288.rowP768L35836S9O0 p w inside
  · subst k
    have same : P768L35838S4O0.box = b := Option.some.inj (sourceP768L35838S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0288.rowP768L35838S4O0 p w inside
  · subst k
    have same : P768L35838S6O0.box = b := Option.some.inj (sourceP768L35838S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0288.rowP768L35838S6O0 p w inside
  · subst k
    have same : P768L35838S8O0.box = b := Option.some.inj (sourceP768L35838S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0288.rowP768L35838S8O0 p w inside
  · subst k
    have same : P768L35849S39O0.box = b := Option.some.inj (sourceP768L35849S39O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0288.rowP768L35849S39O0 p w inside
  · subst k
    have same : P768L35849S41O0.box = b := Option.some.inj (sourceP768L35849S41O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0288.rowP768L35849S41O0 p w inside
  · subst k
    have same : P768L35849S43O0.box = b := Option.some.inj (sourceP768L35849S43O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0288.rowP768L35849S43O0 p w inside
  · subst k
    have same : P768L35849S44O0.box = b := Option.some.inj (sourceP768L35849S44O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0288.rowP768L35849S44O0 p w inside
  · subst k
    have same : P768L35868S8O0.box = b := Option.some.inj (sourceP768L35868S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0288.rowP768L35868S8O0 p w inside
  · subst k
    have same : P768L35869S8O0.box = b := Option.some.inj (sourceP768L35869S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0288.rowP768L35869S8O0 p w inside
  · subst k
    have same : P768L35873S7O0.box = b := Option.some.inj (sourceP768L35873S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0288.rowP768L35873S7O0 p w inside
  · subst k
    have same : P768L35873S8O0.box = b := Option.some.inj (sourceP768L35873S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0288.rowP768L35873S8O0 p w inside
  · subst k
    have same : P768L35873S13O0.box = b := Option.some.inj (sourceP768L35873S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0288.rowP768L35873S13O0 p w inside
  · subst k
    have same : P768L35873S14O0.box = b := Option.some.inj (sourceP768L35873S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0288.rowP768L35873S14O0 p w inside
  · subst k
    have same : P768L35874S2O0.box = b := Option.some.inj (sourceP768L35874S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0288.rowP768L35874S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0288
