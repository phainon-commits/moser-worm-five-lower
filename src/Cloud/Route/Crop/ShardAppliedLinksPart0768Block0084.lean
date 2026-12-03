import Cloud.Route.Crop.AppliedLinksPart0768Block0084
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0084
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27134,4,0),P768L27134S4O0.box),((768,27134,7,0),P768L27134S7O0.box),((768,27137,1,0),P768L27137S1O0.box),((768,27145,4,0),P768L27145S4O0.box),((768,27145,9,0),P768L27145S9O0.box),((768,27152,1,0),P768L27152S1O0.box),((768,27152,2,0),P768L27152S2O0.box),((768,27152,3,0),P768L27152S3O0.box),((768,27152,4,0),P768L27152S4O0.box),((768,27157,2,0),P768L27157S2O0.box),((768,27157,4,0),P768L27157S4O0.box),((768,27157,5,0),P768L27157S5O0.box),((768,27161,9,0),P768L27161S9O0.box),((768,27161,11,0),P768L27161S11O0.box),((768,27161,15,0),P768L27161S15O0.box),((768,27161,16,0),P768L27161S16O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27134S4O0 : source (768,27134,4,0) = some P768L27134S4O0.box := by decide +kernel
theorem sourceP768L27134S7O0 : source (768,27134,7,0) = some P768L27134S7O0.box := by decide +kernel
theorem sourceP768L27137S1O0 : source (768,27137,1,0) = some P768L27137S1O0.box := by decide +kernel
theorem sourceP768L27145S4O0 : source (768,27145,4,0) = some P768L27145S4O0.box := by decide +kernel
theorem sourceP768L27145S9O0 : source (768,27145,9,0) = some P768L27145S9O0.box := by decide +kernel
theorem sourceP768L27152S1O0 : source (768,27152,1,0) = some P768L27152S1O0.box := by decide +kernel
theorem sourceP768L27152S2O0 : source (768,27152,2,0) = some P768L27152S2O0.box := by decide +kernel
theorem sourceP768L27152S3O0 : source (768,27152,3,0) = some P768L27152S3O0.box := by decide +kernel
theorem sourceP768L27152S4O0 : source (768,27152,4,0) = some P768L27152S4O0.box := by decide +kernel
theorem sourceP768L27157S2O0 : source (768,27157,2,0) = some P768L27157S2O0.box := by decide +kernel
theorem sourceP768L27157S4O0 : source (768,27157,4,0) = some P768L27157S4O0.box := by decide +kernel
theorem sourceP768L27157S5O0 : source (768,27157,5,0) = some P768L27157S5O0.box := by decide +kernel
theorem sourceP768L27161S9O0 : source (768,27161,9,0) = some P768L27161S9O0.box := by decide +kernel
theorem sourceP768L27161S11O0 : source (768,27161,11,0) = some P768L27161S11O0.box := by decide +kernel
theorem sourceP768L27161S15O0 : source (768,27161,15,0) = some P768L27161S15O0.box := by decide +kernel
theorem sourceP768L27161S16O0 : source (768,27161,16,0) = some P768L27161S16O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27134,4,0) ∨ k = (768,27134,7,0) ∨ k = (768,27137,1,0) ∨ k = (768,27145,4,0) ∨ k = (768,27145,9,0) ∨ k = (768,27152,1,0) ∨ k = (768,27152,2,0) ∨ k = (768,27152,3,0) ∨ k = (768,27152,4,0) ∨ k = (768,27157,2,0) ∨ k = (768,27157,4,0) ∨ k = (768,27157,5,0) ∨ k = (768,27161,9,0) ∨ k = (768,27161,11,0) ∨ k = (768,27161,15,0) ∨ k = (768,27161,16,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27134S4O0.box = b := Option.some.inj (sourceP768L27134S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0084.rowP768L27134S4O0 p w inside
  · subst k
    have same : P768L27134S7O0.box = b := Option.some.inj (sourceP768L27134S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0084.rowP768L27134S7O0 p w inside
  · subst k
    have same : P768L27137S1O0.box = b := Option.some.inj (sourceP768L27137S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0084.rowP768L27137S1O0 p w inside
  · subst k
    have same : P768L27145S4O0.box = b := Option.some.inj (sourceP768L27145S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0084.rowP768L27145S4O0 p w inside
  · subst k
    have same : P768L27145S9O0.box = b := Option.some.inj (sourceP768L27145S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0084.rowP768L27145S9O0 p w inside
  · subst k
    have same : P768L27152S1O0.box = b := Option.some.inj (sourceP768L27152S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0084.rowP768L27152S1O0 p w inside
  · subst k
    have same : P768L27152S2O0.box = b := Option.some.inj (sourceP768L27152S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0084.rowP768L27152S2O0 p w inside
  · subst k
    have same : P768L27152S3O0.box = b := Option.some.inj (sourceP768L27152S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0084.rowP768L27152S3O0 p w inside
  · subst k
    have same : P768L27152S4O0.box = b := Option.some.inj (sourceP768L27152S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0084.rowP768L27152S4O0 p w inside
  · subst k
    have same : P768L27157S2O0.box = b := Option.some.inj (sourceP768L27157S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0084.rowP768L27157S2O0 p w inside
  · subst k
    have same : P768L27157S4O0.box = b := Option.some.inj (sourceP768L27157S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0084.rowP768L27157S4O0 p w inside
  · subst k
    have same : P768L27157S5O0.box = b := Option.some.inj (sourceP768L27157S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0084.rowP768L27157S5O0 p w inside
  · subst k
    have same : P768L27161S9O0.box = b := Option.some.inj (sourceP768L27161S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0084.rowP768L27161S9O0 p w inside
  · subst k
    have same : P768L27161S11O0.box = b := Option.some.inj (sourceP768L27161S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0084.rowP768L27161S11O0 p w inside
  · subst k
    have same : P768L27161S15O0.box = b := Option.some.inj (sourceP768L27161S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0084.rowP768L27161S15O0 p w inside
  · subst k
    have same : P768L27161S16O0.box = b := Option.some.inj (sourceP768L27161S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0084.rowP768L27161S16O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0084
