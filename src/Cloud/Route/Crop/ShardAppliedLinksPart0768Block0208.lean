import Cloud.Route.Crop.AppliedLinksPart0768Block0208
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0208
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,29856,14,0),P768L29856S14O0.box),((768,29860,4,0),P768L29860S4O0.box),((768,29863,0,0),P768L29863S0O0.box),((768,29863,1,0),P768L29863S1O0.box),((768,29871,8,0),P768L29871S8O0.box),((768,29871,9,0),P768L29871S9O0.box),((768,29890,0,0),P768L29890S0O0.box),((768,29891,0,0),P768L29891S0O0.box),((768,29891,3,0),P768L29891S3O0.box),((768,29894,4,0),P768L29894S4O0.box),((768,29899,7,0),P768L29899S7O0.box),((768,29910,1,0),P768L29910S1O0.box),((768,29910,7,0),P768L29910S7O0.box),((768,29910,14,0),P768L29910S14O0.box),((768,29910,15,0),P768L29910S15O0.box),((768,29910,16,0),P768L29910S16O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L29856S14O0 : source (768,29856,14,0) = some P768L29856S14O0.box := by decide +kernel
theorem sourceP768L29860S4O0 : source (768,29860,4,0) = some P768L29860S4O0.box := by decide +kernel
theorem sourceP768L29863S0O0 : source (768,29863,0,0) = some P768L29863S0O0.box := by decide +kernel
theorem sourceP768L29863S1O0 : source (768,29863,1,0) = some P768L29863S1O0.box := by decide +kernel
theorem sourceP768L29871S8O0 : source (768,29871,8,0) = some P768L29871S8O0.box := by decide +kernel
theorem sourceP768L29871S9O0 : source (768,29871,9,0) = some P768L29871S9O0.box := by decide +kernel
theorem sourceP768L29890S0O0 : source (768,29890,0,0) = some P768L29890S0O0.box := by decide +kernel
theorem sourceP768L29891S0O0 : source (768,29891,0,0) = some P768L29891S0O0.box := by decide +kernel
theorem sourceP768L29891S3O0 : source (768,29891,3,0) = some P768L29891S3O0.box := by decide +kernel
theorem sourceP768L29894S4O0 : source (768,29894,4,0) = some P768L29894S4O0.box := by decide +kernel
theorem sourceP768L29899S7O0 : source (768,29899,7,0) = some P768L29899S7O0.box := by decide +kernel
theorem sourceP768L29910S1O0 : source (768,29910,1,0) = some P768L29910S1O0.box := by decide +kernel
theorem sourceP768L29910S7O0 : source (768,29910,7,0) = some P768L29910S7O0.box := by decide +kernel
theorem sourceP768L29910S14O0 : source (768,29910,14,0) = some P768L29910S14O0.box := by decide +kernel
theorem sourceP768L29910S15O0 : source (768,29910,15,0) = some P768L29910S15O0.box := by decide +kernel
theorem sourceP768L29910S16O0 : source (768,29910,16,0) = some P768L29910S16O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,29856,14,0) ∨ k = (768,29860,4,0) ∨ k = (768,29863,0,0) ∨ k = (768,29863,1,0) ∨ k = (768,29871,8,0) ∨ k = (768,29871,9,0) ∨ k = (768,29890,0,0) ∨ k = (768,29891,0,0) ∨ k = (768,29891,3,0) ∨ k = (768,29894,4,0) ∨ k = (768,29899,7,0) ∨ k = (768,29910,1,0) ∨ k = (768,29910,7,0) ∨ k = (768,29910,14,0) ∨ k = (768,29910,15,0) ∨ k = (768,29910,16,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L29856S14O0.box = b := Option.some.inj (sourceP768L29856S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0208.rowP768L29856S14O0 p w inside
  · subst k
    have same : P768L29860S4O0.box = b := Option.some.inj (sourceP768L29860S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0208.rowP768L29860S4O0 p w inside
  · subst k
    have same : P768L29863S0O0.box = b := Option.some.inj (sourceP768L29863S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0208.rowP768L29863S0O0 p w inside
  · subst k
    have same : P768L29863S1O0.box = b := Option.some.inj (sourceP768L29863S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0208.rowP768L29863S1O0 p w inside
  · subst k
    have same : P768L29871S8O0.box = b := Option.some.inj (sourceP768L29871S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0208.rowP768L29871S8O0 p w inside
  · subst k
    have same : P768L29871S9O0.box = b := Option.some.inj (sourceP768L29871S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0208.rowP768L29871S9O0 p w inside
  · subst k
    have same : P768L29890S0O0.box = b := Option.some.inj (sourceP768L29890S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0208.rowP768L29890S0O0 p w inside
  · subst k
    have same : P768L29891S0O0.box = b := Option.some.inj (sourceP768L29891S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0208.rowP768L29891S0O0 p w inside
  · subst k
    have same : P768L29891S3O0.box = b := Option.some.inj (sourceP768L29891S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0208.rowP768L29891S3O0 p w inside
  · subst k
    have same : P768L29894S4O0.box = b := Option.some.inj (sourceP768L29894S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0208.rowP768L29894S4O0 p w inside
  · subst k
    have same : P768L29899S7O0.box = b := Option.some.inj (sourceP768L29899S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0208.rowP768L29899S7O0 p w inside
  · subst k
    have same : P768L29910S1O0.box = b := Option.some.inj (sourceP768L29910S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0208.rowP768L29910S1O0 p w inside
  · subst k
    have same : P768L29910S7O0.box = b := Option.some.inj (sourceP768L29910S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0208.rowP768L29910S7O0 p w inside
  · subst k
    have same : P768L29910S14O0.box = b := Option.some.inj (sourceP768L29910S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0208.rowP768L29910S14O0 p w inside
  · subst k
    have same : P768L29910S15O0.box = b := Option.some.inj (sourceP768L29910S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0208.rowP768L29910S15O0 p w inside
  · subst k
    have same : P768L29910S16O0.box = b := Option.some.inj (sourceP768L29910S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0208.rowP768L29910S16O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0208
