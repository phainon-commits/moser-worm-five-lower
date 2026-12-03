import Cloud.Route.Crop.AppliedLinksPart0768Block0281
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0281
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,35375,9,0),P768L35375S9O0.box),((768,35378,7,0),P768L35378S7O0.box),((768,35378,11,0),P768L35378S11O0.box),((768,35378,20,0),P768L35378S20O0.box),((768,35378,21,0),P768L35378S21O0.box),((768,35378,22,0),P768L35378S22O0.box),((768,35378,25,0),P768L35378S25O0.box),((768,35378,26,0),P768L35378S26O0.box),((768,35378,27,0),P768L35378S27O0.box),((768,35378,28,0),P768L35378S28O0.box),((768,35378,29,0),P768L35378S29O0.box),((768,35378,32,0),P768L35378S32O0.box),((768,35378,33,0),P768L35378S33O0.box),((768,35382,0,0),P768L35382S0O0.box),((768,35382,12,0),P768L35382S12O0.box),((768,35382,14,0),P768L35382S14O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L35375S9O0 : source (768,35375,9,0) = some P768L35375S9O0.box := by decide +kernel
theorem sourceP768L35378S7O0 : source (768,35378,7,0) = some P768L35378S7O0.box := by decide +kernel
theorem sourceP768L35378S11O0 : source (768,35378,11,0) = some P768L35378S11O0.box := by decide +kernel
theorem sourceP768L35378S20O0 : source (768,35378,20,0) = some P768L35378S20O0.box := by decide +kernel
theorem sourceP768L35378S21O0 : source (768,35378,21,0) = some P768L35378S21O0.box := by decide +kernel
theorem sourceP768L35378S22O0 : source (768,35378,22,0) = some P768L35378S22O0.box := by decide +kernel
theorem sourceP768L35378S25O0 : source (768,35378,25,0) = some P768L35378S25O0.box := by decide +kernel
theorem sourceP768L35378S26O0 : source (768,35378,26,0) = some P768L35378S26O0.box := by decide +kernel
theorem sourceP768L35378S27O0 : source (768,35378,27,0) = some P768L35378S27O0.box := by decide +kernel
theorem sourceP768L35378S28O0 : source (768,35378,28,0) = some P768L35378S28O0.box := by decide +kernel
theorem sourceP768L35378S29O0 : source (768,35378,29,0) = some P768L35378S29O0.box := by decide +kernel
theorem sourceP768L35378S32O0 : source (768,35378,32,0) = some P768L35378S32O0.box := by decide +kernel
theorem sourceP768L35378S33O0 : source (768,35378,33,0) = some P768L35378S33O0.box := by decide +kernel
theorem sourceP768L35382S0O0 : source (768,35382,0,0) = some P768L35382S0O0.box := by decide +kernel
theorem sourceP768L35382S12O0 : source (768,35382,12,0) = some P768L35382S12O0.box := by decide +kernel
theorem sourceP768L35382S14O0 : source (768,35382,14,0) = some P768L35382S14O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,35375,9,0) ∨ k = (768,35378,7,0) ∨ k = (768,35378,11,0) ∨ k = (768,35378,20,0) ∨ k = (768,35378,21,0) ∨ k = (768,35378,22,0) ∨ k = (768,35378,25,0) ∨ k = (768,35378,26,0) ∨ k = (768,35378,27,0) ∨ k = (768,35378,28,0) ∨ k = (768,35378,29,0) ∨ k = (768,35378,32,0) ∨ k = (768,35378,33,0) ∨ k = (768,35382,0,0) ∨ k = (768,35382,12,0) ∨ k = (768,35382,14,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L35375S9O0.box = b := Option.some.inj (sourceP768L35375S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0281.rowP768L35375S9O0 p w inside
  · subst k
    have same : P768L35378S7O0.box = b := Option.some.inj (sourceP768L35378S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0281.rowP768L35378S7O0 p w inside
  · subst k
    have same : P768L35378S11O0.box = b := Option.some.inj (sourceP768L35378S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0281.rowP768L35378S11O0 p w inside
  · subst k
    have same : P768L35378S20O0.box = b := Option.some.inj (sourceP768L35378S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0281.rowP768L35378S20O0 p w inside
  · subst k
    have same : P768L35378S21O0.box = b := Option.some.inj (sourceP768L35378S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0281.rowP768L35378S21O0 p w inside
  · subst k
    have same : P768L35378S22O0.box = b := Option.some.inj (sourceP768L35378S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0281.rowP768L35378S22O0 p w inside
  · subst k
    have same : P768L35378S25O0.box = b := Option.some.inj (sourceP768L35378S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0281.rowP768L35378S25O0 p w inside
  · subst k
    have same : P768L35378S26O0.box = b := Option.some.inj (sourceP768L35378S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0281.rowP768L35378S26O0 p w inside
  · subst k
    have same : P768L35378S27O0.box = b := Option.some.inj (sourceP768L35378S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0281.rowP768L35378S27O0 p w inside
  · subst k
    have same : P768L35378S28O0.box = b := Option.some.inj (sourceP768L35378S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0281.rowP768L35378S28O0 p w inside
  · subst k
    have same : P768L35378S29O0.box = b := Option.some.inj (sourceP768L35378S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0281.rowP768L35378S29O0 p w inside
  · subst k
    have same : P768L35378S32O0.box = b := Option.some.inj (sourceP768L35378S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0281.rowP768L35378S32O0 p w inside
  · subst k
    have same : P768L35378S33O0.box = b := Option.some.inj (sourceP768L35378S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0281.rowP768L35378S33O0 p w inside
  · subst k
    have same : P768L35382S0O0.box = b := Option.some.inj (sourceP768L35382S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0281.rowP768L35382S0O0 p w inside
  · subst k
    have same : P768L35382S12O0.box = b := Option.some.inj (sourceP768L35382S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0281.rowP768L35382S12O0 p w inside
  · subst k
    have same : P768L35382S14O0.box = b := Option.some.inj (sourceP768L35382S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0281.rowP768L35382S14O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0281
