import Cloud.Route.Crop.AppliedLinksPart0768Block0127
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0127
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27564,0,0),P768L27564S0O0.box),((768,27564,1,0),P768L27564S1O0.box),((768,27564,2,0),P768L27564S2O0.box),((768,27564,3,0),P768L27564S3O0.box),((768,27564,4,0),P768L27564S4O0.box),((768,27564,5,0),P768L27564S5O0.box),((768,27564,6,0),P768L27564S6O0.box),((768,27564,7,0),P768L27564S7O0.box),((768,27564,8,0),P768L27564S8O0.box),((768,27564,9,0),P768L27564S9O0.box),((768,27564,10,0),P768L27564S10O0.box),((768,27564,11,0),P768L27564S11O0.box),((768,27564,12,0),P768L27564S12O0.box),((768,27564,13,0),P768L27564S13O0.box),((768,27564,14,0),P768L27564S14O0.box),((768,27567,0,0),P768L27567S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27564S0O0 : source (768,27564,0,0) = some P768L27564S0O0.box := by decide +kernel
theorem sourceP768L27564S1O0 : source (768,27564,1,0) = some P768L27564S1O0.box := by decide +kernel
theorem sourceP768L27564S2O0 : source (768,27564,2,0) = some P768L27564S2O0.box := by decide +kernel
theorem sourceP768L27564S3O0 : source (768,27564,3,0) = some P768L27564S3O0.box := by decide +kernel
theorem sourceP768L27564S4O0 : source (768,27564,4,0) = some P768L27564S4O0.box := by decide +kernel
theorem sourceP768L27564S5O0 : source (768,27564,5,0) = some P768L27564S5O0.box := by decide +kernel
theorem sourceP768L27564S6O0 : source (768,27564,6,0) = some P768L27564S6O0.box := by decide +kernel
theorem sourceP768L27564S7O0 : source (768,27564,7,0) = some P768L27564S7O0.box := by decide +kernel
theorem sourceP768L27564S8O0 : source (768,27564,8,0) = some P768L27564S8O0.box := by decide +kernel
theorem sourceP768L27564S9O0 : source (768,27564,9,0) = some P768L27564S9O0.box := by decide +kernel
theorem sourceP768L27564S10O0 : source (768,27564,10,0) = some P768L27564S10O0.box := by decide +kernel
theorem sourceP768L27564S11O0 : source (768,27564,11,0) = some P768L27564S11O0.box := by decide +kernel
theorem sourceP768L27564S12O0 : source (768,27564,12,0) = some P768L27564S12O0.box := by decide +kernel
theorem sourceP768L27564S13O0 : source (768,27564,13,0) = some P768L27564S13O0.box := by decide +kernel
theorem sourceP768L27564S14O0 : source (768,27564,14,0) = some P768L27564S14O0.box := by decide +kernel
theorem sourceP768L27567S0O0 : source (768,27567,0,0) = some P768L27567S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27564,0,0) ∨ k = (768,27564,1,0) ∨ k = (768,27564,2,0) ∨ k = (768,27564,3,0) ∨ k = (768,27564,4,0) ∨ k = (768,27564,5,0) ∨ k = (768,27564,6,0) ∨ k = (768,27564,7,0) ∨ k = (768,27564,8,0) ∨ k = (768,27564,9,0) ∨ k = (768,27564,10,0) ∨ k = (768,27564,11,0) ∨ k = (768,27564,12,0) ∨ k = (768,27564,13,0) ∨ k = (768,27564,14,0) ∨ k = (768,27567,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27564S0O0.box = b := Option.some.inj (sourceP768L27564S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0127.rowP768L27564S0O0 p w inside
  · subst k
    have same : P768L27564S1O0.box = b := Option.some.inj (sourceP768L27564S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0127.rowP768L27564S1O0 p w inside
  · subst k
    have same : P768L27564S2O0.box = b := Option.some.inj (sourceP768L27564S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0127.rowP768L27564S2O0 p w inside
  · subst k
    have same : P768L27564S3O0.box = b := Option.some.inj (sourceP768L27564S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0127.rowP768L27564S3O0 p w inside
  · subst k
    have same : P768L27564S4O0.box = b := Option.some.inj (sourceP768L27564S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0127.rowP768L27564S4O0 p w inside
  · subst k
    have same : P768L27564S5O0.box = b := Option.some.inj (sourceP768L27564S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0127.rowP768L27564S5O0 p w inside
  · subst k
    have same : P768L27564S6O0.box = b := Option.some.inj (sourceP768L27564S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0127.rowP768L27564S6O0 p w inside
  · subst k
    have same : P768L27564S7O0.box = b := Option.some.inj (sourceP768L27564S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0127.rowP768L27564S7O0 p w inside
  · subst k
    have same : P768L27564S8O0.box = b := Option.some.inj (sourceP768L27564S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0127.rowP768L27564S8O0 p w inside
  · subst k
    have same : P768L27564S9O0.box = b := Option.some.inj (sourceP768L27564S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0127.rowP768L27564S9O0 p w inside
  · subst k
    have same : P768L27564S10O0.box = b := Option.some.inj (sourceP768L27564S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0127.rowP768L27564S10O0 p w inside
  · subst k
    have same : P768L27564S11O0.box = b := Option.some.inj (sourceP768L27564S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0127.rowP768L27564S11O0 p w inside
  · subst k
    have same : P768L27564S12O0.box = b := Option.some.inj (sourceP768L27564S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0127.rowP768L27564S12O0 p w inside
  · subst k
    have same : P768L27564S13O0.box = b := Option.some.inj (sourceP768L27564S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0127.rowP768L27564S13O0 p w inside
  · subst k
    have same : P768L27564S14O0.box = b := Option.some.inj (sourceP768L27564S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0127.rowP768L27564S14O0 p w inside
  · subst k
    have same : P768L27567S0O0.box = b := Option.some.inj (sourceP768L27567S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0127.rowP768L27567S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0127
