import Cloud.Route.Crop.AppliedLinksPart0768Block0159
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0159
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27738,2,0),P768L27738S2O0.box),((768,27748,1,0),P768L27748S1O0.box),((768,27748,2,0),P768L27748S2O0.box),((768,27748,7,0),P768L27748S7O0.box),((768,27749,1,0),P768L27749S1O0.box),((768,27749,2,0),P768L27749S2O0.box),((768,27749,3,0),P768L27749S3O0.box),((768,27750,6,0),P768L27750S6O0.box),((768,27755,3,0),P768L27755S3O0.box),((768,27755,8,0),P768L27755S8O0.box),((768,27757,1,0),P768L27757S1O0.box),((768,27767,2,0),P768L27767S2O0.box),((768,27775,7,0),P768L27775S7O0.box),((768,27775,8,0),P768L27775S8O0.box),((768,27775,9,0),P768L27775S9O0.box),((768,27775,10,0),P768L27775S10O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27738S2O0 : source (768,27738,2,0) = some P768L27738S2O0.box := by decide +kernel
theorem sourceP768L27748S1O0 : source (768,27748,1,0) = some P768L27748S1O0.box := by decide +kernel
theorem sourceP768L27748S2O0 : source (768,27748,2,0) = some P768L27748S2O0.box := by decide +kernel
theorem sourceP768L27748S7O0 : source (768,27748,7,0) = some P768L27748S7O0.box := by decide +kernel
theorem sourceP768L27749S1O0 : source (768,27749,1,0) = some P768L27749S1O0.box := by decide +kernel
theorem sourceP768L27749S2O0 : source (768,27749,2,0) = some P768L27749S2O0.box := by decide +kernel
theorem sourceP768L27749S3O0 : source (768,27749,3,0) = some P768L27749S3O0.box := by decide +kernel
theorem sourceP768L27750S6O0 : source (768,27750,6,0) = some P768L27750S6O0.box := by decide +kernel
theorem sourceP768L27755S3O0 : source (768,27755,3,0) = some P768L27755S3O0.box := by decide +kernel
theorem sourceP768L27755S8O0 : source (768,27755,8,0) = some P768L27755S8O0.box := by decide +kernel
theorem sourceP768L27757S1O0 : source (768,27757,1,0) = some P768L27757S1O0.box := by decide +kernel
theorem sourceP768L27767S2O0 : source (768,27767,2,0) = some P768L27767S2O0.box := by decide +kernel
theorem sourceP768L27775S7O0 : source (768,27775,7,0) = some P768L27775S7O0.box := by decide +kernel
theorem sourceP768L27775S8O0 : source (768,27775,8,0) = some P768L27775S8O0.box := by decide +kernel
theorem sourceP768L27775S9O0 : source (768,27775,9,0) = some P768L27775S9O0.box := by decide +kernel
theorem sourceP768L27775S10O0 : source (768,27775,10,0) = some P768L27775S10O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27738,2,0) ∨ k = (768,27748,1,0) ∨ k = (768,27748,2,0) ∨ k = (768,27748,7,0) ∨ k = (768,27749,1,0) ∨ k = (768,27749,2,0) ∨ k = (768,27749,3,0) ∨ k = (768,27750,6,0) ∨ k = (768,27755,3,0) ∨ k = (768,27755,8,0) ∨ k = (768,27757,1,0) ∨ k = (768,27767,2,0) ∨ k = (768,27775,7,0) ∨ k = (768,27775,8,0) ∨ k = (768,27775,9,0) ∨ k = (768,27775,10,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27738S2O0.box = b := Option.some.inj (sourceP768L27738S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0159.rowP768L27738S2O0 p w inside
  · subst k
    have same : P768L27748S1O0.box = b := Option.some.inj (sourceP768L27748S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0159.rowP768L27748S1O0 p w inside
  · subst k
    have same : P768L27748S2O0.box = b := Option.some.inj (sourceP768L27748S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0159.rowP768L27748S2O0 p w inside
  · subst k
    have same : P768L27748S7O0.box = b := Option.some.inj (sourceP768L27748S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0159.rowP768L27748S7O0 p w inside
  · subst k
    have same : P768L27749S1O0.box = b := Option.some.inj (sourceP768L27749S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0159.rowP768L27749S1O0 p w inside
  · subst k
    have same : P768L27749S2O0.box = b := Option.some.inj (sourceP768L27749S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0159.rowP768L27749S2O0 p w inside
  · subst k
    have same : P768L27749S3O0.box = b := Option.some.inj (sourceP768L27749S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0159.rowP768L27749S3O0 p w inside
  · subst k
    have same : P768L27750S6O0.box = b := Option.some.inj (sourceP768L27750S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0159.rowP768L27750S6O0 p w inside
  · subst k
    have same : P768L27755S3O0.box = b := Option.some.inj (sourceP768L27755S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0159.rowP768L27755S3O0 p w inside
  · subst k
    have same : P768L27755S8O0.box = b := Option.some.inj (sourceP768L27755S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0159.rowP768L27755S8O0 p w inside
  · subst k
    have same : P768L27757S1O0.box = b := Option.some.inj (sourceP768L27757S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0159.rowP768L27757S1O0 p w inside
  · subst k
    have same : P768L27767S2O0.box = b := Option.some.inj (sourceP768L27767S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0159.rowP768L27767S2O0 p w inside
  · subst k
    have same : P768L27775S7O0.box = b := Option.some.inj (sourceP768L27775S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0159.rowP768L27775S7O0 p w inside
  · subst k
    have same : P768L27775S8O0.box = b := Option.some.inj (sourceP768L27775S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0159.rowP768L27775S8O0 p w inside
  · subst k
    have same : P768L27775S9O0.box = b := Option.some.inj (sourceP768L27775S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0159.rowP768L27775S9O0 p w inside
  · subst k
    have same : P768L27775S10O0.box = b := Option.some.inj (sourceP768L27775S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0159.rowP768L27775S10O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0159
