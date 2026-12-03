import Cloud.Route.Crop.AppliedLinksPart0768Block0160
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0160
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27775,15,0),P768L27775S15O0.box),((768,27775,20,0),P768L27775S20O0.box),((768,27775,21,0),P768L27775S21O0.box),((768,27775,22,0),P768L27775S22O0.box),((768,27775,29,0),P768L27775S29O0.box),((768,27775,31,0),P768L27775S31O0.box),((768,27775,32,0),P768L27775S32O0.box),((768,27775,33,0),P768L27775S33O0.box),((768,27775,34,0),P768L27775S34O0.box),((768,27775,35,0),P768L27775S35O0.box),((768,27775,36,0),P768L27775S36O0.box),((768,27775,40,0),P768L27775S40O0.box),((768,27775,42,0),P768L27775S42O0.box),((768,27775,43,0),P768L27775S43O0.box),((768,27775,44,0),P768L27775S44O0.box),((768,27775,45,0),P768L27775S45O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27775S15O0 : source (768,27775,15,0) = some P768L27775S15O0.box := by decide +kernel
theorem sourceP768L27775S20O0 : source (768,27775,20,0) = some P768L27775S20O0.box := by decide +kernel
theorem sourceP768L27775S21O0 : source (768,27775,21,0) = some P768L27775S21O0.box := by decide +kernel
theorem sourceP768L27775S22O0 : source (768,27775,22,0) = some P768L27775S22O0.box := by decide +kernel
theorem sourceP768L27775S29O0 : source (768,27775,29,0) = some P768L27775S29O0.box := by decide +kernel
theorem sourceP768L27775S31O0 : source (768,27775,31,0) = some P768L27775S31O0.box := by decide +kernel
theorem sourceP768L27775S32O0 : source (768,27775,32,0) = some P768L27775S32O0.box := by decide +kernel
theorem sourceP768L27775S33O0 : source (768,27775,33,0) = some P768L27775S33O0.box := by decide +kernel
theorem sourceP768L27775S34O0 : source (768,27775,34,0) = some P768L27775S34O0.box := by decide +kernel
theorem sourceP768L27775S35O0 : source (768,27775,35,0) = some P768L27775S35O0.box := by decide +kernel
theorem sourceP768L27775S36O0 : source (768,27775,36,0) = some P768L27775S36O0.box := by decide +kernel
theorem sourceP768L27775S40O0 : source (768,27775,40,0) = some P768L27775S40O0.box := by decide +kernel
theorem sourceP768L27775S42O0 : source (768,27775,42,0) = some P768L27775S42O0.box := by decide +kernel
theorem sourceP768L27775S43O0 : source (768,27775,43,0) = some P768L27775S43O0.box := by decide +kernel
theorem sourceP768L27775S44O0 : source (768,27775,44,0) = some P768L27775S44O0.box := by decide +kernel
theorem sourceP768L27775S45O0 : source (768,27775,45,0) = some P768L27775S45O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27775,15,0) ∨ k = (768,27775,20,0) ∨ k = (768,27775,21,0) ∨ k = (768,27775,22,0) ∨ k = (768,27775,29,0) ∨ k = (768,27775,31,0) ∨ k = (768,27775,32,0) ∨ k = (768,27775,33,0) ∨ k = (768,27775,34,0) ∨ k = (768,27775,35,0) ∨ k = (768,27775,36,0) ∨ k = (768,27775,40,0) ∨ k = (768,27775,42,0) ∨ k = (768,27775,43,0) ∨ k = (768,27775,44,0) ∨ k = (768,27775,45,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27775S15O0.box = b := Option.some.inj (sourceP768L27775S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0160.rowP768L27775S15O0 p w inside
  · subst k
    have same : P768L27775S20O0.box = b := Option.some.inj (sourceP768L27775S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0160.rowP768L27775S20O0 p w inside
  · subst k
    have same : P768L27775S21O0.box = b := Option.some.inj (sourceP768L27775S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0160.rowP768L27775S21O0 p w inside
  · subst k
    have same : P768L27775S22O0.box = b := Option.some.inj (sourceP768L27775S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0160.rowP768L27775S22O0 p w inside
  · subst k
    have same : P768L27775S29O0.box = b := Option.some.inj (sourceP768L27775S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0160.rowP768L27775S29O0 p w inside
  · subst k
    have same : P768L27775S31O0.box = b := Option.some.inj (sourceP768L27775S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0160.rowP768L27775S31O0 p w inside
  · subst k
    have same : P768L27775S32O0.box = b := Option.some.inj (sourceP768L27775S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0160.rowP768L27775S32O0 p w inside
  · subst k
    have same : P768L27775S33O0.box = b := Option.some.inj (sourceP768L27775S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0160.rowP768L27775S33O0 p w inside
  · subst k
    have same : P768L27775S34O0.box = b := Option.some.inj (sourceP768L27775S34O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0160.rowP768L27775S34O0 p w inside
  · subst k
    have same : P768L27775S35O0.box = b := Option.some.inj (sourceP768L27775S35O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0160.rowP768L27775S35O0 p w inside
  · subst k
    have same : P768L27775S36O0.box = b := Option.some.inj (sourceP768L27775S36O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0160.rowP768L27775S36O0 p w inside
  · subst k
    have same : P768L27775S40O0.box = b := Option.some.inj (sourceP768L27775S40O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0160.rowP768L27775S40O0 p w inside
  · subst k
    have same : P768L27775S42O0.box = b := Option.some.inj (sourceP768L27775S42O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0160.rowP768L27775S42O0 p w inside
  · subst k
    have same : P768L27775S43O0.box = b := Option.some.inj (sourceP768L27775S43O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0160.rowP768L27775S43O0 p w inside
  · subst k
    have same : P768L27775S44O0.box = b := Option.some.inj (sourceP768L27775S44O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0160.rowP768L27775S44O0 p w inside
  · subst k
    have same : P768L27775S45O0.box = b := Option.some.inj (sourceP768L27775S45O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0160.rowP768L27775S45O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0160
