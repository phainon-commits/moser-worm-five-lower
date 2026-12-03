import Cloud.Route.Crop.AppliedLinksPart0768Block0233
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0233
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,30552,28,0),P768L30552S28O0.box),((768,30553,6,0),P768L30553S6O0.box),((768,30553,9,0),P768L30553S9O0.box),((768,30553,21,0),P768L30553S21O0.box),((768,30553,23,0),P768L30553S23O0.box),((768,30553,25,0),P768L30553S25O0.box),((768,30554,3,0),P768L30554S3O0.box),((768,30554,13,0),P768L30554S13O0.box),((768,30554,15,0),P768L30554S15O0.box),((768,30559,0,0),P768L30559S0O0.box),((768,30560,0,0),P768L30560S0O0.box),((768,30568,11,0),P768L30568S11O0.box),((768,30568,22,0),P768L30568S22O0.box),((768,30575,16,0),P768L30575S16O0.box),((768,30579,7,0),P768L30579S7O0.box),((768,30579,11,0),P768L30579S11O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L30552S28O0 : source (768,30552,28,0) = some P768L30552S28O0.box := by decide +kernel
theorem sourceP768L30553S6O0 : source (768,30553,6,0) = some P768L30553S6O0.box := by decide +kernel
theorem sourceP768L30553S9O0 : source (768,30553,9,0) = some P768L30553S9O0.box := by decide +kernel
theorem sourceP768L30553S21O0 : source (768,30553,21,0) = some P768L30553S21O0.box := by decide +kernel
theorem sourceP768L30553S23O0 : source (768,30553,23,0) = some P768L30553S23O0.box := by decide +kernel
theorem sourceP768L30553S25O0 : source (768,30553,25,0) = some P768L30553S25O0.box := by decide +kernel
theorem sourceP768L30554S3O0 : source (768,30554,3,0) = some P768L30554S3O0.box := by decide +kernel
theorem sourceP768L30554S13O0 : source (768,30554,13,0) = some P768L30554S13O0.box := by decide +kernel
theorem sourceP768L30554S15O0 : source (768,30554,15,0) = some P768L30554S15O0.box := by decide +kernel
theorem sourceP768L30559S0O0 : source (768,30559,0,0) = some P768L30559S0O0.box := by decide +kernel
theorem sourceP768L30560S0O0 : source (768,30560,0,0) = some P768L30560S0O0.box := by decide +kernel
theorem sourceP768L30568S11O0 : source (768,30568,11,0) = some P768L30568S11O0.box := by decide +kernel
theorem sourceP768L30568S22O0 : source (768,30568,22,0) = some P768L30568S22O0.box := by decide +kernel
theorem sourceP768L30575S16O0 : source (768,30575,16,0) = some P768L30575S16O0.box := by decide +kernel
theorem sourceP768L30579S7O0 : source (768,30579,7,0) = some P768L30579S7O0.box := by decide +kernel
theorem sourceP768L30579S11O0 : source (768,30579,11,0) = some P768L30579S11O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,30552,28,0) ∨ k = (768,30553,6,0) ∨ k = (768,30553,9,0) ∨ k = (768,30553,21,0) ∨ k = (768,30553,23,0) ∨ k = (768,30553,25,0) ∨ k = (768,30554,3,0) ∨ k = (768,30554,13,0) ∨ k = (768,30554,15,0) ∨ k = (768,30559,0,0) ∨ k = (768,30560,0,0) ∨ k = (768,30568,11,0) ∨ k = (768,30568,22,0) ∨ k = (768,30575,16,0) ∨ k = (768,30579,7,0) ∨ k = (768,30579,11,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L30552S28O0.box = b := Option.some.inj (sourceP768L30552S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0233.rowP768L30552S28O0 p w inside
  · subst k
    have same : P768L30553S6O0.box = b := Option.some.inj (sourceP768L30553S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0233.rowP768L30553S6O0 p w inside
  · subst k
    have same : P768L30553S9O0.box = b := Option.some.inj (sourceP768L30553S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0233.rowP768L30553S9O0 p w inside
  · subst k
    have same : P768L30553S21O0.box = b := Option.some.inj (sourceP768L30553S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0233.rowP768L30553S21O0 p w inside
  · subst k
    have same : P768L30553S23O0.box = b := Option.some.inj (sourceP768L30553S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0233.rowP768L30553S23O0 p w inside
  · subst k
    have same : P768L30553S25O0.box = b := Option.some.inj (sourceP768L30553S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0233.rowP768L30553S25O0 p w inside
  · subst k
    have same : P768L30554S3O0.box = b := Option.some.inj (sourceP768L30554S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0233.rowP768L30554S3O0 p w inside
  · subst k
    have same : P768L30554S13O0.box = b := Option.some.inj (sourceP768L30554S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0233.rowP768L30554S13O0 p w inside
  · subst k
    have same : P768L30554S15O0.box = b := Option.some.inj (sourceP768L30554S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0233.rowP768L30554S15O0 p w inside
  · subst k
    have same : P768L30559S0O0.box = b := Option.some.inj (sourceP768L30559S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0233.rowP768L30559S0O0 p w inside
  · subst k
    have same : P768L30560S0O0.box = b := Option.some.inj (sourceP768L30560S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0233.rowP768L30560S0O0 p w inside
  · subst k
    have same : P768L30568S11O0.box = b := Option.some.inj (sourceP768L30568S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0233.rowP768L30568S11O0 p w inside
  · subst k
    have same : P768L30568S22O0.box = b := Option.some.inj (sourceP768L30568S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0233.rowP768L30568S22O0 p w inside
  · subst k
    have same : P768L30575S16O0.box = b := Option.some.inj (sourceP768L30575S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0233.rowP768L30575S16O0 p w inside
  · subst k
    have same : P768L30579S7O0.box = b := Option.some.inj (sourceP768L30579S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0233.rowP768L30579S7O0 p w inside
  · subst k
    have same : P768L30579S11O0.box = b := Option.some.inj (sourceP768L30579S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0233.rowP768L30579S11O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0233
