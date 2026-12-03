import Cloud.Route.Crop.AppliedLinksPart0768Block0253
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0253
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,34624,8,0),P768L34624S8O0.box),((768,34624,12,0),P768L34624S12O0.box),((768,34624,20,0),P768L34624S20O0.box),((768,34624,22,0),P768L34624S22O0.box),((768,34624,23,0),P768L34624S23O0.box),((768,34625,3,0),P768L34625S3O0.box),((768,34625,4,0),P768L34625S4O0.box),((768,34625,8,0),P768L34625S8O0.box),((768,34625,15,0),P768L34625S15O0.box),((768,34625,16,0),P768L34625S16O0.box),((768,34626,6,0),P768L34626S6O0.box),((768,34626,7,0),P768L34626S7O0.box),((768,34626,10,0),P768L34626S10O0.box),((768,34626,11,0),P768L34626S11O0.box),((768,34626,24,0),P768L34626S24O0.box),((768,34626,29,0),P768L34626S29O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L34624S8O0 : source (768,34624,8,0) = some P768L34624S8O0.box := by decide +kernel
theorem sourceP768L34624S12O0 : source (768,34624,12,0) = some P768L34624S12O0.box := by decide +kernel
theorem sourceP768L34624S20O0 : source (768,34624,20,0) = some P768L34624S20O0.box := by decide +kernel
theorem sourceP768L34624S22O0 : source (768,34624,22,0) = some P768L34624S22O0.box := by decide +kernel
theorem sourceP768L34624S23O0 : source (768,34624,23,0) = some P768L34624S23O0.box := by decide +kernel
theorem sourceP768L34625S3O0 : source (768,34625,3,0) = some P768L34625S3O0.box := by decide +kernel
theorem sourceP768L34625S4O0 : source (768,34625,4,0) = some P768L34625S4O0.box := by decide +kernel
theorem sourceP768L34625S8O0 : source (768,34625,8,0) = some P768L34625S8O0.box := by decide +kernel
theorem sourceP768L34625S15O0 : source (768,34625,15,0) = some P768L34625S15O0.box := by decide +kernel
theorem sourceP768L34625S16O0 : source (768,34625,16,0) = some P768L34625S16O0.box := by decide +kernel
theorem sourceP768L34626S6O0 : source (768,34626,6,0) = some P768L34626S6O0.box := by decide +kernel
theorem sourceP768L34626S7O0 : source (768,34626,7,0) = some P768L34626S7O0.box := by decide +kernel
theorem sourceP768L34626S10O0 : source (768,34626,10,0) = some P768L34626S10O0.box := by decide +kernel
theorem sourceP768L34626S11O0 : source (768,34626,11,0) = some P768L34626S11O0.box := by decide +kernel
theorem sourceP768L34626S24O0 : source (768,34626,24,0) = some P768L34626S24O0.box := by decide +kernel
theorem sourceP768L34626S29O0 : source (768,34626,29,0) = some P768L34626S29O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,34624,8,0) ∨ k = (768,34624,12,0) ∨ k = (768,34624,20,0) ∨ k = (768,34624,22,0) ∨ k = (768,34624,23,0) ∨ k = (768,34625,3,0) ∨ k = (768,34625,4,0) ∨ k = (768,34625,8,0) ∨ k = (768,34625,15,0) ∨ k = (768,34625,16,0) ∨ k = (768,34626,6,0) ∨ k = (768,34626,7,0) ∨ k = (768,34626,10,0) ∨ k = (768,34626,11,0) ∨ k = (768,34626,24,0) ∨ k = (768,34626,29,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L34624S8O0.box = b := Option.some.inj (sourceP768L34624S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0253.rowP768L34624S8O0 p w inside
  · subst k
    have same : P768L34624S12O0.box = b := Option.some.inj (sourceP768L34624S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0253.rowP768L34624S12O0 p w inside
  · subst k
    have same : P768L34624S20O0.box = b := Option.some.inj (sourceP768L34624S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0253.rowP768L34624S20O0 p w inside
  · subst k
    have same : P768L34624S22O0.box = b := Option.some.inj (sourceP768L34624S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0253.rowP768L34624S22O0 p w inside
  · subst k
    have same : P768L34624S23O0.box = b := Option.some.inj (sourceP768L34624S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0253.rowP768L34624S23O0 p w inside
  · subst k
    have same : P768L34625S3O0.box = b := Option.some.inj (sourceP768L34625S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0253.rowP768L34625S3O0 p w inside
  · subst k
    have same : P768L34625S4O0.box = b := Option.some.inj (sourceP768L34625S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0253.rowP768L34625S4O0 p w inside
  · subst k
    have same : P768L34625S8O0.box = b := Option.some.inj (sourceP768L34625S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0253.rowP768L34625S8O0 p w inside
  · subst k
    have same : P768L34625S15O0.box = b := Option.some.inj (sourceP768L34625S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0253.rowP768L34625S15O0 p w inside
  · subst k
    have same : P768L34625S16O0.box = b := Option.some.inj (sourceP768L34625S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0253.rowP768L34625S16O0 p w inside
  · subst k
    have same : P768L34626S6O0.box = b := Option.some.inj (sourceP768L34626S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0253.rowP768L34626S6O0 p w inside
  · subst k
    have same : P768L34626S7O0.box = b := Option.some.inj (sourceP768L34626S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0253.rowP768L34626S7O0 p w inside
  · subst k
    have same : P768L34626S10O0.box = b := Option.some.inj (sourceP768L34626S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0253.rowP768L34626S10O0 p w inside
  · subst k
    have same : P768L34626S11O0.box = b := Option.some.inj (sourceP768L34626S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0253.rowP768L34626S11O0 p w inside
  · subst k
    have same : P768L34626S24O0.box = b := Option.some.inj (sourceP768L34626S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0253.rowP768L34626S24O0 p w inside
  · subst k
    have same : P768L34626S29O0.box = b := Option.some.inj (sourceP768L34626S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0253.rowP768L34626S29O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0253
