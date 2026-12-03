import Cloud.Route.Crop.AppliedLinksPart0768Block0144
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0144
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27671,6,0),P768L27671S6O0.box),((768,27671,7,0),P768L27671S7O0.box),((768,27671,8,0),P768L27671S8O0.box),((768,27671,11,0),P768L27671S11O0.box),((768,27671,12,0),P768L27671S12O0.box),((768,27671,14,0),P768L27671S14O0.box),((768,27671,15,0),P768L27671S15O0.box),((768,27671,16,0),P768L27671S16O0.box),((768,27671,18,0),P768L27671S18O0.box),((768,27671,22,0),P768L27671S22O0.box),((768,27671,23,0),P768L27671S23O0.box),((768,27671,24,0),P768L27671S24O0.box),((768,27671,25,0),P768L27671S25O0.box),((768,27671,30,0),P768L27671S30O0.box),((768,27671,31,0),P768L27671S31O0.box),((768,27671,36,0),P768L27671S36O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27671S6O0 : source (768,27671,6,0) = some P768L27671S6O0.box := by decide +kernel
theorem sourceP768L27671S7O0 : source (768,27671,7,0) = some P768L27671S7O0.box := by decide +kernel
theorem sourceP768L27671S8O0 : source (768,27671,8,0) = some P768L27671S8O0.box := by decide +kernel
theorem sourceP768L27671S11O0 : source (768,27671,11,0) = some P768L27671S11O0.box := by decide +kernel
theorem sourceP768L27671S12O0 : source (768,27671,12,0) = some P768L27671S12O0.box := by decide +kernel
theorem sourceP768L27671S14O0 : source (768,27671,14,0) = some P768L27671S14O0.box := by decide +kernel
theorem sourceP768L27671S15O0 : source (768,27671,15,0) = some P768L27671S15O0.box := by decide +kernel
theorem sourceP768L27671S16O0 : source (768,27671,16,0) = some P768L27671S16O0.box := by decide +kernel
theorem sourceP768L27671S18O0 : source (768,27671,18,0) = some P768L27671S18O0.box := by decide +kernel
theorem sourceP768L27671S22O0 : source (768,27671,22,0) = some P768L27671S22O0.box := by decide +kernel
theorem sourceP768L27671S23O0 : source (768,27671,23,0) = some P768L27671S23O0.box := by decide +kernel
theorem sourceP768L27671S24O0 : source (768,27671,24,0) = some P768L27671S24O0.box := by decide +kernel
theorem sourceP768L27671S25O0 : source (768,27671,25,0) = some P768L27671S25O0.box := by decide +kernel
theorem sourceP768L27671S30O0 : source (768,27671,30,0) = some P768L27671S30O0.box := by decide +kernel
theorem sourceP768L27671S31O0 : source (768,27671,31,0) = some P768L27671S31O0.box := by decide +kernel
theorem sourceP768L27671S36O0 : source (768,27671,36,0) = some P768L27671S36O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27671,6,0) ∨ k = (768,27671,7,0) ∨ k = (768,27671,8,0) ∨ k = (768,27671,11,0) ∨ k = (768,27671,12,0) ∨ k = (768,27671,14,0) ∨ k = (768,27671,15,0) ∨ k = (768,27671,16,0) ∨ k = (768,27671,18,0) ∨ k = (768,27671,22,0) ∨ k = (768,27671,23,0) ∨ k = (768,27671,24,0) ∨ k = (768,27671,25,0) ∨ k = (768,27671,30,0) ∨ k = (768,27671,31,0) ∨ k = (768,27671,36,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27671S6O0.box = b := Option.some.inj (sourceP768L27671S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0144.rowP768L27671S6O0 p w inside
  · subst k
    have same : P768L27671S7O0.box = b := Option.some.inj (sourceP768L27671S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0144.rowP768L27671S7O0 p w inside
  · subst k
    have same : P768L27671S8O0.box = b := Option.some.inj (sourceP768L27671S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0144.rowP768L27671S8O0 p w inside
  · subst k
    have same : P768L27671S11O0.box = b := Option.some.inj (sourceP768L27671S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0144.rowP768L27671S11O0 p w inside
  · subst k
    have same : P768L27671S12O0.box = b := Option.some.inj (sourceP768L27671S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0144.rowP768L27671S12O0 p w inside
  · subst k
    have same : P768L27671S14O0.box = b := Option.some.inj (sourceP768L27671S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0144.rowP768L27671S14O0 p w inside
  · subst k
    have same : P768L27671S15O0.box = b := Option.some.inj (sourceP768L27671S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0144.rowP768L27671S15O0 p w inside
  · subst k
    have same : P768L27671S16O0.box = b := Option.some.inj (sourceP768L27671S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0144.rowP768L27671S16O0 p w inside
  · subst k
    have same : P768L27671S18O0.box = b := Option.some.inj (sourceP768L27671S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0144.rowP768L27671S18O0 p w inside
  · subst k
    have same : P768L27671S22O0.box = b := Option.some.inj (sourceP768L27671S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0144.rowP768L27671S22O0 p w inside
  · subst k
    have same : P768L27671S23O0.box = b := Option.some.inj (sourceP768L27671S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0144.rowP768L27671S23O0 p w inside
  · subst k
    have same : P768L27671S24O0.box = b := Option.some.inj (sourceP768L27671S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0144.rowP768L27671S24O0 p w inside
  · subst k
    have same : P768L27671S25O0.box = b := Option.some.inj (sourceP768L27671S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0144.rowP768L27671S25O0 p w inside
  · subst k
    have same : P768L27671S30O0.box = b := Option.some.inj (sourceP768L27671S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0144.rowP768L27671S30O0 p w inside
  · subst k
    have same : P768L27671S31O0.box = b := Option.some.inj (sourceP768L27671S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0144.rowP768L27671S31O0 p w inside
  · subst k
    have same : P768L27671S36O0.box = b := Option.some.inj (sourceP768L27671S36O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0144.rowP768L27671S36O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0144
