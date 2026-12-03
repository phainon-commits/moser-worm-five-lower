import Cloud.Route.Crop.AppliedLinksPart0768Block0185
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0185
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,28894,13,0),P768L28894S13O0.box),((768,28894,14,0),P768L28894S14O0.box),((768,28894,16,0),P768L28894S16O0.box),((768,28894,17,0),P768L28894S17O0.box),((768,28898,3,0),P768L28898S3O0.box),((768,28898,12,0),P768L28898S12O0.box),((768,28898,13,0),P768L28898S13O0.box),((768,28899,1,0),P768L28899S1O0.box),((768,28899,2,0),P768L28899S2O0.box),((768,28899,3,0),P768L28899S3O0.box),((768,28899,9,0),P768L28899S9O0.box),((768,28899,10,0),P768L28899S10O0.box),((768,28899,11,0),P768L28899S11O0.box),((768,28899,12,0),P768L28899S12O0.box),((768,28899,13,0),P768L28899S13O0.box),((768,28900,0,0),P768L28900S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L28894S13O0 : source (768,28894,13,0) = some P768L28894S13O0.box := by decide +kernel
theorem sourceP768L28894S14O0 : source (768,28894,14,0) = some P768L28894S14O0.box := by decide +kernel
theorem sourceP768L28894S16O0 : source (768,28894,16,0) = some P768L28894S16O0.box := by decide +kernel
theorem sourceP768L28894S17O0 : source (768,28894,17,0) = some P768L28894S17O0.box := by decide +kernel
theorem sourceP768L28898S3O0 : source (768,28898,3,0) = some P768L28898S3O0.box := by decide +kernel
theorem sourceP768L28898S12O0 : source (768,28898,12,0) = some P768L28898S12O0.box := by decide +kernel
theorem sourceP768L28898S13O0 : source (768,28898,13,0) = some P768L28898S13O0.box := by decide +kernel
theorem sourceP768L28899S1O0 : source (768,28899,1,0) = some P768L28899S1O0.box := by decide +kernel
theorem sourceP768L28899S2O0 : source (768,28899,2,0) = some P768L28899S2O0.box := by decide +kernel
theorem sourceP768L28899S3O0 : source (768,28899,3,0) = some P768L28899S3O0.box := by decide +kernel
theorem sourceP768L28899S9O0 : source (768,28899,9,0) = some P768L28899S9O0.box := by decide +kernel
theorem sourceP768L28899S10O0 : source (768,28899,10,0) = some P768L28899S10O0.box := by decide +kernel
theorem sourceP768L28899S11O0 : source (768,28899,11,0) = some P768L28899S11O0.box := by decide +kernel
theorem sourceP768L28899S12O0 : source (768,28899,12,0) = some P768L28899S12O0.box := by decide +kernel
theorem sourceP768L28899S13O0 : source (768,28899,13,0) = some P768L28899S13O0.box := by decide +kernel
theorem sourceP768L28900S0O0 : source (768,28900,0,0) = some P768L28900S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,28894,13,0) ∨ k = (768,28894,14,0) ∨ k = (768,28894,16,0) ∨ k = (768,28894,17,0) ∨ k = (768,28898,3,0) ∨ k = (768,28898,12,0) ∨ k = (768,28898,13,0) ∨ k = (768,28899,1,0) ∨ k = (768,28899,2,0) ∨ k = (768,28899,3,0) ∨ k = (768,28899,9,0) ∨ k = (768,28899,10,0) ∨ k = (768,28899,11,0) ∨ k = (768,28899,12,0) ∨ k = (768,28899,13,0) ∨ k = (768,28900,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L28894S13O0.box = b := Option.some.inj (sourceP768L28894S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0185.rowP768L28894S13O0 p w inside
  · subst k
    have same : P768L28894S14O0.box = b := Option.some.inj (sourceP768L28894S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0185.rowP768L28894S14O0 p w inside
  · subst k
    have same : P768L28894S16O0.box = b := Option.some.inj (sourceP768L28894S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0185.rowP768L28894S16O0 p w inside
  · subst k
    have same : P768L28894S17O0.box = b := Option.some.inj (sourceP768L28894S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0185.rowP768L28894S17O0 p w inside
  · subst k
    have same : P768L28898S3O0.box = b := Option.some.inj (sourceP768L28898S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0185.rowP768L28898S3O0 p w inside
  · subst k
    have same : P768L28898S12O0.box = b := Option.some.inj (sourceP768L28898S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0185.rowP768L28898S12O0 p w inside
  · subst k
    have same : P768L28898S13O0.box = b := Option.some.inj (sourceP768L28898S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0185.rowP768L28898S13O0 p w inside
  · subst k
    have same : P768L28899S1O0.box = b := Option.some.inj (sourceP768L28899S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0185.rowP768L28899S1O0 p w inside
  · subst k
    have same : P768L28899S2O0.box = b := Option.some.inj (sourceP768L28899S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0185.rowP768L28899S2O0 p w inside
  · subst k
    have same : P768L28899S3O0.box = b := Option.some.inj (sourceP768L28899S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0185.rowP768L28899S3O0 p w inside
  · subst k
    have same : P768L28899S9O0.box = b := Option.some.inj (sourceP768L28899S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0185.rowP768L28899S9O0 p w inside
  · subst k
    have same : P768L28899S10O0.box = b := Option.some.inj (sourceP768L28899S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0185.rowP768L28899S10O0 p w inside
  · subst k
    have same : P768L28899S11O0.box = b := Option.some.inj (sourceP768L28899S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0185.rowP768L28899S11O0 p w inside
  · subst k
    have same : P768L28899S12O0.box = b := Option.some.inj (sourceP768L28899S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0185.rowP768L28899S12O0 p w inside
  · subst k
    have same : P768L28899S13O0.box = b := Option.some.inj (sourceP768L28899S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0185.rowP768L28899S13O0 p w inside
  · subst k
    have same : P768L28900S0O0.box = b := Option.some.inj (sourceP768L28900S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0185.rowP768L28900S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0185
