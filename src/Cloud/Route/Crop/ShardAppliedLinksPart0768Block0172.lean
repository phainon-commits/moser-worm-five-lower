import Cloud.Route.Crop.AppliedLinksPart0768Block0172
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0172
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,28473,0,0),P768L28473S0O0.box),((768,28473,3,0),P768L28473S3O0.box),((768,28484,1,0),P768L28484S1O0.box),((768,28484,2,0),P768L28484S2O0.box),((768,28489,0,0),P768L28489S0O0.box),((768,28494,1,0),P768L28494S1O0.box),((768,28508,0,0),P768L28508S0O0.box),((768,28508,1,0),P768L28508S1O0.box),((768,28508,2,0),P768L28508S2O0.box),((768,28509,0,0),P768L28509S0O0.box),((768,28509,1,0),P768L28509S1O0.box),((768,28509,2,0),P768L28509S2O0.box),((768,28524,0,0),P768L28524S0O0.box),((768,28524,1,0),P768L28524S1O0.box),((768,28526,0,0),P768L28526S0O0.box),((768,28548,0,0),P768L28548S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L28473S0O0 : source (768,28473,0,0) = some P768L28473S0O0.box := by decide +kernel
theorem sourceP768L28473S3O0 : source (768,28473,3,0) = some P768L28473S3O0.box := by decide +kernel
theorem sourceP768L28484S1O0 : source (768,28484,1,0) = some P768L28484S1O0.box := by decide +kernel
theorem sourceP768L28484S2O0 : source (768,28484,2,0) = some P768L28484S2O0.box := by decide +kernel
theorem sourceP768L28489S0O0 : source (768,28489,0,0) = some P768L28489S0O0.box := by decide +kernel
theorem sourceP768L28494S1O0 : source (768,28494,1,0) = some P768L28494S1O0.box := by decide +kernel
theorem sourceP768L28508S0O0 : source (768,28508,0,0) = some P768L28508S0O0.box := by decide +kernel
theorem sourceP768L28508S1O0 : source (768,28508,1,0) = some P768L28508S1O0.box := by decide +kernel
theorem sourceP768L28508S2O0 : source (768,28508,2,0) = some P768L28508S2O0.box := by decide +kernel
theorem sourceP768L28509S0O0 : source (768,28509,0,0) = some P768L28509S0O0.box := by decide +kernel
theorem sourceP768L28509S1O0 : source (768,28509,1,0) = some P768L28509S1O0.box := by decide +kernel
theorem sourceP768L28509S2O0 : source (768,28509,2,0) = some P768L28509S2O0.box := by decide +kernel
theorem sourceP768L28524S0O0 : source (768,28524,0,0) = some P768L28524S0O0.box := by decide +kernel
theorem sourceP768L28524S1O0 : source (768,28524,1,0) = some P768L28524S1O0.box := by decide +kernel
theorem sourceP768L28526S0O0 : source (768,28526,0,0) = some P768L28526S0O0.box := by decide +kernel
theorem sourceP768L28548S0O0 : source (768,28548,0,0) = some P768L28548S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,28473,0,0) ∨ k = (768,28473,3,0) ∨ k = (768,28484,1,0) ∨ k = (768,28484,2,0) ∨ k = (768,28489,0,0) ∨ k = (768,28494,1,0) ∨ k = (768,28508,0,0) ∨ k = (768,28508,1,0) ∨ k = (768,28508,2,0) ∨ k = (768,28509,0,0) ∨ k = (768,28509,1,0) ∨ k = (768,28509,2,0) ∨ k = (768,28524,0,0) ∨ k = (768,28524,1,0) ∨ k = (768,28526,0,0) ∨ k = (768,28548,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L28473S0O0.box = b := Option.some.inj (sourceP768L28473S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0172.rowP768L28473S0O0 p w inside
  · subst k
    have same : P768L28473S3O0.box = b := Option.some.inj (sourceP768L28473S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0172.rowP768L28473S3O0 p w inside
  · subst k
    have same : P768L28484S1O0.box = b := Option.some.inj (sourceP768L28484S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0172.rowP768L28484S1O0 p w inside
  · subst k
    have same : P768L28484S2O0.box = b := Option.some.inj (sourceP768L28484S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0172.rowP768L28484S2O0 p w inside
  · subst k
    have same : P768L28489S0O0.box = b := Option.some.inj (sourceP768L28489S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0172.rowP768L28489S0O0 p w inside
  · subst k
    have same : P768L28494S1O0.box = b := Option.some.inj (sourceP768L28494S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0172.rowP768L28494S1O0 p w inside
  · subst k
    have same : P768L28508S0O0.box = b := Option.some.inj (sourceP768L28508S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0172.rowP768L28508S0O0 p w inside
  · subst k
    have same : P768L28508S1O0.box = b := Option.some.inj (sourceP768L28508S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0172.rowP768L28508S1O0 p w inside
  · subst k
    have same : P768L28508S2O0.box = b := Option.some.inj (sourceP768L28508S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0172.rowP768L28508S2O0 p w inside
  · subst k
    have same : P768L28509S0O0.box = b := Option.some.inj (sourceP768L28509S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0172.rowP768L28509S0O0 p w inside
  · subst k
    have same : P768L28509S1O0.box = b := Option.some.inj (sourceP768L28509S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0172.rowP768L28509S1O0 p w inside
  · subst k
    have same : P768L28509S2O0.box = b := Option.some.inj (sourceP768L28509S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0172.rowP768L28509S2O0 p w inside
  · subst k
    have same : P768L28524S0O0.box = b := Option.some.inj (sourceP768L28524S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0172.rowP768L28524S0O0 p w inside
  · subst k
    have same : P768L28524S1O0.box = b := Option.some.inj (sourceP768L28524S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0172.rowP768L28524S1O0 p w inside
  · subst k
    have same : P768L28526S0O0.box = b := Option.some.inj (sourceP768L28526S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0172.rowP768L28526S0O0 p w inside
  · subst k
    have same : P768L28548S0O0.box = b := Option.some.inj (sourceP768L28548S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0172.rowP768L28548S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0172
