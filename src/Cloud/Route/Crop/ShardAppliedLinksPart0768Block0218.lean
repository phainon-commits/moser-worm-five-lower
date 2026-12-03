import Cloud.Route.Crop.AppliedLinksPart0768Block0218
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0218
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,30208,22,0),P768L30208S22O0.box),((768,30208,23,0),P768L30208S23O0.box),((768,30210,1,0),P768L30210S1O0.box),((768,30210,2,0),P768L30210S2O0.box),((768,30210,7,0),P768L30210S7O0.box),((768,30210,11,0),P768L30210S11O0.box),((768,30210,12,0),P768L30210S12O0.box),((768,30210,17,0),P768L30210S17O0.box),((768,30210,18,0),P768L30210S18O0.box),((768,30211,2,0),P768L30211S2O0.box),((768,30211,3,0),P768L30211S3O0.box),((768,30211,9,0),P768L30211S9O0.box),((768,30211,14,0),P768L30211S14O0.box),((768,30211,16,0),P768L30211S16O0.box),((768,30211,23,0),P768L30211S23O0.box),((768,30213,9,0),P768L30213S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L30208S22O0 : source (768,30208,22,0) = some P768L30208S22O0.box := by decide +kernel
theorem sourceP768L30208S23O0 : source (768,30208,23,0) = some P768L30208S23O0.box := by decide +kernel
theorem sourceP768L30210S1O0 : source (768,30210,1,0) = some P768L30210S1O0.box := by decide +kernel
theorem sourceP768L30210S2O0 : source (768,30210,2,0) = some P768L30210S2O0.box := by decide +kernel
theorem sourceP768L30210S7O0 : source (768,30210,7,0) = some P768L30210S7O0.box := by decide +kernel
theorem sourceP768L30210S11O0 : source (768,30210,11,0) = some P768L30210S11O0.box := by decide +kernel
theorem sourceP768L30210S12O0 : source (768,30210,12,0) = some P768L30210S12O0.box := by decide +kernel
theorem sourceP768L30210S17O0 : source (768,30210,17,0) = some P768L30210S17O0.box := by decide +kernel
theorem sourceP768L30210S18O0 : source (768,30210,18,0) = some P768L30210S18O0.box := by decide +kernel
theorem sourceP768L30211S2O0 : source (768,30211,2,0) = some P768L30211S2O0.box := by decide +kernel
theorem sourceP768L30211S3O0 : source (768,30211,3,0) = some P768L30211S3O0.box := by decide +kernel
theorem sourceP768L30211S9O0 : source (768,30211,9,0) = some P768L30211S9O0.box := by decide +kernel
theorem sourceP768L30211S14O0 : source (768,30211,14,0) = some P768L30211S14O0.box := by decide +kernel
theorem sourceP768L30211S16O0 : source (768,30211,16,0) = some P768L30211S16O0.box := by decide +kernel
theorem sourceP768L30211S23O0 : source (768,30211,23,0) = some P768L30211S23O0.box := by decide +kernel
theorem sourceP768L30213S9O0 : source (768,30213,9,0) = some P768L30213S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,30208,22,0) ∨ k = (768,30208,23,0) ∨ k = (768,30210,1,0) ∨ k = (768,30210,2,0) ∨ k = (768,30210,7,0) ∨ k = (768,30210,11,0) ∨ k = (768,30210,12,0) ∨ k = (768,30210,17,0) ∨ k = (768,30210,18,0) ∨ k = (768,30211,2,0) ∨ k = (768,30211,3,0) ∨ k = (768,30211,9,0) ∨ k = (768,30211,14,0) ∨ k = (768,30211,16,0) ∨ k = (768,30211,23,0) ∨ k = (768,30213,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L30208S22O0.box = b := Option.some.inj (sourceP768L30208S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0218.rowP768L30208S22O0 p w inside
  · subst k
    have same : P768L30208S23O0.box = b := Option.some.inj (sourceP768L30208S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0218.rowP768L30208S23O0 p w inside
  · subst k
    have same : P768L30210S1O0.box = b := Option.some.inj (sourceP768L30210S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0218.rowP768L30210S1O0 p w inside
  · subst k
    have same : P768L30210S2O0.box = b := Option.some.inj (sourceP768L30210S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0218.rowP768L30210S2O0 p w inside
  · subst k
    have same : P768L30210S7O0.box = b := Option.some.inj (sourceP768L30210S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0218.rowP768L30210S7O0 p w inside
  · subst k
    have same : P768L30210S11O0.box = b := Option.some.inj (sourceP768L30210S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0218.rowP768L30210S11O0 p w inside
  · subst k
    have same : P768L30210S12O0.box = b := Option.some.inj (sourceP768L30210S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0218.rowP768L30210S12O0 p w inside
  · subst k
    have same : P768L30210S17O0.box = b := Option.some.inj (sourceP768L30210S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0218.rowP768L30210S17O0 p w inside
  · subst k
    have same : P768L30210S18O0.box = b := Option.some.inj (sourceP768L30210S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0218.rowP768L30210S18O0 p w inside
  · subst k
    have same : P768L30211S2O0.box = b := Option.some.inj (sourceP768L30211S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0218.rowP768L30211S2O0 p w inside
  · subst k
    have same : P768L30211S3O0.box = b := Option.some.inj (sourceP768L30211S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0218.rowP768L30211S3O0 p w inside
  · subst k
    have same : P768L30211S9O0.box = b := Option.some.inj (sourceP768L30211S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0218.rowP768L30211S9O0 p w inside
  · subst k
    have same : P768L30211S14O0.box = b := Option.some.inj (sourceP768L30211S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0218.rowP768L30211S14O0 p w inside
  · subst k
    have same : P768L30211S16O0.box = b := Option.some.inj (sourceP768L30211S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0218.rowP768L30211S16O0 p w inside
  · subst k
    have same : P768L30211S23O0.box = b := Option.some.inj (sourceP768L30211S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0218.rowP768L30211S23O0 p w inside
  · subst k
    have same : P768L30213S9O0.box = b := Option.some.inj (sourceP768L30213S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0218.rowP768L30213S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0218
