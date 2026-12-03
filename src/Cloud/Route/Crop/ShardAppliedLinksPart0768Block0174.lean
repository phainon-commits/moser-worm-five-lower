import Cloud.Route.Crop.AppliedLinksPart0768Block0174
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0174
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,28618,1,0),P768L28618S1O0.box),((768,28618,2,0),P768L28618S2O0.box),((768,28618,6,0),P768L28618S6O0.box),((768,28618,7,0),P768L28618S7O0.box),((768,28624,0,0),P768L28624S0O0.box),((768,28630,0,0),P768L28630S0O0.box),((768,28630,3,0),P768L28630S3O0.box),((768,28642,0,0),P768L28642S0O0.box),((768,28655,0,0),P768L28655S0O0.box),((768,28671,1,0),P768L28671S1O0.box),((768,28671,2,0),P768L28671S2O0.box),((768,28671,7,0),P768L28671S7O0.box),((768,28680,0,0),P768L28680S0O0.box),((768,28680,1,0),P768L28680S1O0.box),((768,28688,0,0),P768L28688S0O0.box),((768,28688,2,0),P768L28688S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L28618S1O0 : source (768,28618,1,0) = some P768L28618S1O0.box := by decide +kernel
theorem sourceP768L28618S2O0 : source (768,28618,2,0) = some P768L28618S2O0.box := by decide +kernel
theorem sourceP768L28618S6O0 : source (768,28618,6,0) = some P768L28618S6O0.box := by decide +kernel
theorem sourceP768L28618S7O0 : source (768,28618,7,0) = some P768L28618S7O0.box := by decide +kernel
theorem sourceP768L28624S0O0 : source (768,28624,0,0) = some P768L28624S0O0.box := by decide +kernel
theorem sourceP768L28630S0O0 : source (768,28630,0,0) = some P768L28630S0O0.box := by decide +kernel
theorem sourceP768L28630S3O0 : source (768,28630,3,0) = some P768L28630S3O0.box := by decide +kernel
theorem sourceP768L28642S0O0 : source (768,28642,0,0) = some P768L28642S0O0.box := by decide +kernel
theorem sourceP768L28655S0O0 : source (768,28655,0,0) = some P768L28655S0O0.box := by decide +kernel
theorem sourceP768L28671S1O0 : source (768,28671,1,0) = some P768L28671S1O0.box := by decide +kernel
theorem sourceP768L28671S2O0 : source (768,28671,2,0) = some P768L28671S2O0.box := by decide +kernel
theorem sourceP768L28671S7O0 : source (768,28671,7,0) = some P768L28671S7O0.box := by decide +kernel
theorem sourceP768L28680S0O0 : source (768,28680,0,0) = some P768L28680S0O0.box := by decide +kernel
theorem sourceP768L28680S1O0 : source (768,28680,1,0) = some P768L28680S1O0.box := by decide +kernel
theorem sourceP768L28688S0O0 : source (768,28688,0,0) = some P768L28688S0O0.box := by decide +kernel
theorem sourceP768L28688S2O0 : source (768,28688,2,0) = some P768L28688S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,28618,1,0) ∨ k = (768,28618,2,0) ∨ k = (768,28618,6,0) ∨ k = (768,28618,7,0) ∨ k = (768,28624,0,0) ∨ k = (768,28630,0,0) ∨ k = (768,28630,3,0) ∨ k = (768,28642,0,0) ∨ k = (768,28655,0,0) ∨ k = (768,28671,1,0) ∨ k = (768,28671,2,0) ∨ k = (768,28671,7,0) ∨ k = (768,28680,0,0) ∨ k = (768,28680,1,0) ∨ k = (768,28688,0,0) ∨ k = (768,28688,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L28618S1O0.box = b := Option.some.inj (sourceP768L28618S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0174.rowP768L28618S1O0 p w inside
  · subst k
    have same : P768L28618S2O0.box = b := Option.some.inj (sourceP768L28618S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0174.rowP768L28618S2O0 p w inside
  · subst k
    have same : P768L28618S6O0.box = b := Option.some.inj (sourceP768L28618S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0174.rowP768L28618S6O0 p w inside
  · subst k
    have same : P768L28618S7O0.box = b := Option.some.inj (sourceP768L28618S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0174.rowP768L28618S7O0 p w inside
  · subst k
    have same : P768L28624S0O0.box = b := Option.some.inj (sourceP768L28624S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0174.rowP768L28624S0O0 p w inside
  · subst k
    have same : P768L28630S0O0.box = b := Option.some.inj (sourceP768L28630S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0174.rowP768L28630S0O0 p w inside
  · subst k
    have same : P768L28630S3O0.box = b := Option.some.inj (sourceP768L28630S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0174.rowP768L28630S3O0 p w inside
  · subst k
    have same : P768L28642S0O0.box = b := Option.some.inj (sourceP768L28642S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0174.rowP768L28642S0O0 p w inside
  · subst k
    have same : P768L28655S0O0.box = b := Option.some.inj (sourceP768L28655S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0174.rowP768L28655S0O0 p w inside
  · subst k
    have same : P768L28671S1O0.box = b := Option.some.inj (sourceP768L28671S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0174.rowP768L28671S1O0 p w inside
  · subst k
    have same : P768L28671S2O0.box = b := Option.some.inj (sourceP768L28671S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0174.rowP768L28671S2O0 p w inside
  · subst k
    have same : P768L28671S7O0.box = b := Option.some.inj (sourceP768L28671S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0174.rowP768L28671S7O0 p w inside
  · subst k
    have same : P768L28680S0O0.box = b := Option.some.inj (sourceP768L28680S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0174.rowP768L28680S0O0 p w inside
  · subst k
    have same : P768L28680S1O0.box = b := Option.some.inj (sourceP768L28680S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0174.rowP768L28680S1O0 p w inside
  · subst k
    have same : P768L28688S0O0.box = b := Option.some.inj (sourceP768L28688S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0174.rowP768L28688S0O0 p w inside
  · subst k
    have same : P768L28688S2O0.box = b := Option.some.inj (sourceP768L28688S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0174.rowP768L28688S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0174
