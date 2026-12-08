import Cloud.Route.Crop.AppliedLinksPart0768Block0272
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0272
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,34883,29,0),P768L34883S29O0.box),((768,34883,30,0),P768L34883S30O0.box),((768,34883,31,0),P768L34883S31O0.box),((768,34883,32,0),P768L34883S32O0.box),((768,34883,35,0),P768L34883S35O0.box),((768,34883,36,0),P768L34883S36O0.box),((768,34884,0,0),P768L34884S0O0.box),((768,34884,1,0),P768L34884S1O0.box),((768,34884,3,0),P768L34884S3O0.box),((768,34884,4,0),P768L34884S4O0.box),((768,34884,6,0),P768L34884S6O0.box),((768,34884,7,0),P768L34884S7O0.box),((768,34884,14,0),P768L34884S14O0.box),((768,34884,15,0),P768L34884S15O0.box),((768,34884,16,0),P768L34884S16O0.box),((768,34884,19,0),P768L34884S19O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L34883S29O0 : source (768,34883,29,0) = some P768L34883S29O0.box := by decide +kernel
theorem sourceP768L34883S30O0 : source (768,34883,30,0) = some P768L34883S30O0.box := by decide +kernel
theorem sourceP768L34883S31O0 : source (768,34883,31,0) = some P768L34883S31O0.box := by decide +kernel
theorem sourceP768L34883S32O0 : source (768,34883,32,0) = some P768L34883S32O0.box := by decide +kernel
theorem sourceP768L34883S35O0 : source (768,34883,35,0) = some P768L34883S35O0.box := by decide +kernel
theorem sourceP768L34883S36O0 : source (768,34883,36,0) = some P768L34883S36O0.box := by decide +kernel
theorem sourceP768L34884S0O0 : source (768,34884,0,0) = some P768L34884S0O0.box := by decide +kernel
theorem sourceP768L34884S1O0 : source (768,34884,1,0) = some P768L34884S1O0.box := by decide +kernel
theorem sourceP768L34884S3O0 : source (768,34884,3,0) = some P768L34884S3O0.box := by decide +kernel
theorem sourceP768L34884S4O0 : source (768,34884,4,0) = some P768L34884S4O0.box := by decide +kernel
theorem sourceP768L34884S6O0 : source (768,34884,6,0) = some P768L34884S6O0.box := by decide +kernel
theorem sourceP768L34884S7O0 : source (768,34884,7,0) = some P768L34884S7O0.box := by decide +kernel
theorem sourceP768L34884S14O0 : source (768,34884,14,0) = some P768L34884S14O0.box := by decide +kernel
theorem sourceP768L34884S15O0 : source (768,34884,15,0) = some P768L34884S15O0.box := by decide +kernel
theorem sourceP768L34884S16O0 : source (768,34884,16,0) = some P768L34884S16O0.box := by decide +kernel
theorem sourceP768L34884S19O0 : source (768,34884,19,0) = some P768L34884S19O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,34883,29,0) ∨ k = (768,34883,30,0) ∨ k = (768,34883,31,0) ∨ k = (768,34883,32,0) ∨ k = (768,34883,35,0) ∨ k = (768,34883,36,0) ∨ k = (768,34884,0,0) ∨ k = (768,34884,1,0) ∨ k = (768,34884,3,0) ∨ k = (768,34884,4,0) ∨ k = (768,34884,6,0) ∨ k = (768,34884,7,0) ∨ k = (768,34884,14,0) ∨ k = (768,34884,15,0) ∨ k = (768,34884,16,0) ∨ k = (768,34884,19,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L34883S29O0.box = b := Option.some.inj (sourceP768L34883S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0272.rowP768L34883S29O0 p w inside
  · subst k
    have same : P768L34883S30O0.box = b := Option.some.inj (sourceP768L34883S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0272.rowP768L34883S30O0 p w inside
  · subst k
    have same : P768L34883S31O0.box = b := Option.some.inj (sourceP768L34883S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0272.rowP768L34883S31O0 p w inside
  · subst k
    have same : P768L34883S32O0.box = b := Option.some.inj (sourceP768L34883S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0272.rowP768L34883S32O0 p w inside
  · subst k
    have same : P768L34883S35O0.box = b := Option.some.inj (sourceP768L34883S35O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0272.rowP768L34883S35O0 p w inside
  · subst k
    have same : P768L34883S36O0.box = b := Option.some.inj (sourceP768L34883S36O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0272.rowP768L34883S36O0 p w inside
  · subst k
    have same : P768L34884S0O0.box = b := Option.some.inj (sourceP768L34884S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0272.rowP768L34884S0O0 p w inside
  · subst k
    have same : P768L34884S1O0.box = b := Option.some.inj (sourceP768L34884S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0272.rowP768L34884S1O0 p w inside
  · subst k
    have same : P768L34884S3O0.box = b := Option.some.inj (sourceP768L34884S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0272.rowP768L34884S3O0 p w inside
  · subst k
    have same : P768L34884S4O0.box = b := Option.some.inj (sourceP768L34884S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0272.rowP768L34884S4O0 p w inside
  · subst k
    have same : P768L34884S6O0.box = b := Option.some.inj (sourceP768L34884S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0272.rowP768L34884S6O0 p w inside
  · subst k
    have same : P768L34884S7O0.box = b := Option.some.inj (sourceP768L34884S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0272.rowP768L34884S7O0 p w inside
  · subst k
    have same : P768L34884S14O0.box = b := Option.some.inj (sourceP768L34884S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0272.rowP768L34884S14O0 p w inside
  · subst k
    have same : P768L34884S15O0.box = b := Option.some.inj (sourceP768L34884S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0272.rowP768L34884S15O0 p w inside
  · subst k
    have same : P768L34884S16O0.box = b := Option.some.inj (sourceP768L34884S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0272.rowP768L34884S16O0 p w inside
  · subst k
    have same : P768L34884S19O0.box = b := Option.some.inj (sourceP768L34884S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0272.rowP768L34884S19O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0272
