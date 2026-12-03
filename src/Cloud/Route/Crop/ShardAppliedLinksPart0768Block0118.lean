import Cloud.Route.Crop.AppliedLinksPart0768Block0118
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0118
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27537,9,0),P768L27537S9O0.box),((768,27537,13,0),P768L27537S13O0.box),((768,27537,14,0),P768L27537S14O0.box),((768,27537,17,0),P768L27537S17O0.box),((768,27537,21,0),P768L27537S21O0.box),((768,27537,24,0),P768L27537S24O0.box),((768,27537,25,0),P768L27537S25O0.box),((768,27537,26,0),P768L27537S26O0.box),((768,27537,27,0),P768L27537S27O0.box),((768,27537,28,0),P768L27537S28O0.box),((768,27537,29,0),P768L27537S29O0.box),((768,27537,30,0),P768L27537S30O0.box),((768,27537,31,0),P768L27537S31O0.box),((768,27537,32,0),P768L27537S32O0.box),((768,27538,0,0),P768L27538S0O0.box),((768,27538,1,0),P768L27538S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27537S9O0 : source (768,27537,9,0) = some P768L27537S9O0.box := by decide +kernel
theorem sourceP768L27537S13O0 : source (768,27537,13,0) = some P768L27537S13O0.box := by decide +kernel
theorem sourceP768L27537S14O0 : source (768,27537,14,0) = some P768L27537S14O0.box := by decide +kernel
theorem sourceP768L27537S17O0 : source (768,27537,17,0) = some P768L27537S17O0.box := by decide +kernel
theorem sourceP768L27537S21O0 : source (768,27537,21,0) = some P768L27537S21O0.box := by decide +kernel
theorem sourceP768L27537S24O0 : source (768,27537,24,0) = some P768L27537S24O0.box := by decide +kernel
theorem sourceP768L27537S25O0 : source (768,27537,25,0) = some P768L27537S25O0.box := by decide +kernel
theorem sourceP768L27537S26O0 : source (768,27537,26,0) = some P768L27537S26O0.box := by decide +kernel
theorem sourceP768L27537S27O0 : source (768,27537,27,0) = some P768L27537S27O0.box := by decide +kernel
theorem sourceP768L27537S28O0 : source (768,27537,28,0) = some P768L27537S28O0.box := by decide +kernel
theorem sourceP768L27537S29O0 : source (768,27537,29,0) = some P768L27537S29O0.box := by decide +kernel
theorem sourceP768L27537S30O0 : source (768,27537,30,0) = some P768L27537S30O0.box := by decide +kernel
theorem sourceP768L27537S31O0 : source (768,27537,31,0) = some P768L27537S31O0.box := by decide +kernel
theorem sourceP768L27537S32O0 : source (768,27537,32,0) = some P768L27537S32O0.box := by decide +kernel
theorem sourceP768L27538S0O0 : source (768,27538,0,0) = some P768L27538S0O0.box := by decide +kernel
theorem sourceP768L27538S1O0 : source (768,27538,1,0) = some P768L27538S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27537,9,0) ∨ k = (768,27537,13,0) ∨ k = (768,27537,14,0) ∨ k = (768,27537,17,0) ∨ k = (768,27537,21,0) ∨ k = (768,27537,24,0) ∨ k = (768,27537,25,0) ∨ k = (768,27537,26,0) ∨ k = (768,27537,27,0) ∨ k = (768,27537,28,0) ∨ k = (768,27537,29,0) ∨ k = (768,27537,30,0) ∨ k = (768,27537,31,0) ∨ k = (768,27537,32,0) ∨ k = (768,27538,0,0) ∨ k = (768,27538,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27537S9O0.box = b := Option.some.inj (sourceP768L27537S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0118.rowP768L27537S9O0 p w inside
  · subst k
    have same : P768L27537S13O0.box = b := Option.some.inj (sourceP768L27537S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0118.rowP768L27537S13O0 p w inside
  · subst k
    have same : P768L27537S14O0.box = b := Option.some.inj (sourceP768L27537S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0118.rowP768L27537S14O0 p w inside
  · subst k
    have same : P768L27537S17O0.box = b := Option.some.inj (sourceP768L27537S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0118.rowP768L27537S17O0 p w inside
  · subst k
    have same : P768L27537S21O0.box = b := Option.some.inj (sourceP768L27537S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0118.rowP768L27537S21O0 p w inside
  · subst k
    have same : P768L27537S24O0.box = b := Option.some.inj (sourceP768L27537S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0118.rowP768L27537S24O0 p w inside
  · subst k
    have same : P768L27537S25O0.box = b := Option.some.inj (sourceP768L27537S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0118.rowP768L27537S25O0 p w inside
  · subst k
    have same : P768L27537S26O0.box = b := Option.some.inj (sourceP768L27537S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0118.rowP768L27537S26O0 p w inside
  · subst k
    have same : P768L27537S27O0.box = b := Option.some.inj (sourceP768L27537S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0118.rowP768L27537S27O0 p w inside
  · subst k
    have same : P768L27537S28O0.box = b := Option.some.inj (sourceP768L27537S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0118.rowP768L27537S28O0 p w inside
  · subst k
    have same : P768L27537S29O0.box = b := Option.some.inj (sourceP768L27537S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0118.rowP768L27537S29O0 p w inside
  · subst k
    have same : P768L27537S30O0.box = b := Option.some.inj (sourceP768L27537S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0118.rowP768L27537S30O0 p w inside
  · subst k
    have same : P768L27537S31O0.box = b := Option.some.inj (sourceP768L27537S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0118.rowP768L27537S31O0 p w inside
  · subst k
    have same : P768L27537S32O0.box = b := Option.some.inj (sourceP768L27537S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0118.rowP768L27537S32O0 p w inside
  · subst k
    have same : P768L27538S0O0.box = b := Option.some.inj (sourceP768L27538S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0118.rowP768L27538S0O0 p w inside
  · subst k
    have same : P768L27538S1O0.box = b := Option.some.inj (sourceP768L27538S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0118.rowP768L27538S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0118
