import Cloud.Route.Crop.AppliedLinksPart0768Block0119
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0119
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27538,3,0),P768L27538S3O0.box),((768,27538,4,0),P768L27538S4O0.box),((768,27538,5,0),P768L27538S5O0.box),((768,27538,6,0),P768L27538S6O0.box),((768,27538,7,0),P768L27538S7O0.box),((768,27538,8,0),P768L27538S8O0.box),((768,27538,9,0),P768L27538S9O0.box),((768,27538,14,0),P768L27538S14O0.box),((768,27538,15,0),P768L27538S15O0.box),((768,27538,16,0),P768L27538S16O0.box),((768,27538,17,0),P768L27538S17O0.box),((768,27538,20,0),P768L27538S20O0.box),((768,27538,22,0),P768L27538S22O0.box),((768,27538,23,0),P768L27538S23O0.box),((768,27538,24,0),P768L27538S24O0.box),((768,27538,25,0),P768L27538S25O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27538S3O0 : source (768,27538,3,0) = some P768L27538S3O0.box := by decide +kernel
theorem sourceP768L27538S4O0 : source (768,27538,4,0) = some P768L27538S4O0.box := by decide +kernel
theorem sourceP768L27538S5O0 : source (768,27538,5,0) = some P768L27538S5O0.box := by decide +kernel
theorem sourceP768L27538S6O0 : source (768,27538,6,0) = some P768L27538S6O0.box := by decide +kernel
theorem sourceP768L27538S7O0 : source (768,27538,7,0) = some P768L27538S7O0.box := by decide +kernel
theorem sourceP768L27538S8O0 : source (768,27538,8,0) = some P768L27538S8O0.box := by decide +kernel
theorem sourceP768L27538S9O0 : source (768,27538,9,0) = some P768L27538S9O0.box := by decide +kernel
theorem sourceP768L27538S14O0 : source (768,27538,14,0) = some P768L27538S14O0.box := by decide +kernel
theorem sourceP768L27538S15O0 : source (768,27538,15,0) = some P768L27538S15O0.box := by decide +kernel
theorem sourceP768L27538S16O0 : source (768,27538,16,0) = some P768L27538S16O0.box := by decide +kernel
theorem sourceP768L27538S17O0 : source (768,27538,17,0) = some P768L27538S17O0.box := by decide +kernel
theorem sourceP768L27538S20O0 : source (768,27538,20,0) = some P768L27538S20O0.box := by decide +kernel
theorem sourceP768L27538S22O0 : source (768,27538,22,0) = some P768L27538S22O0.box := by decide +kernel
theorem sourceP768L27538S23O0 : source (768,27538,23,0) = some P768L27538S23O0.box := by decide +kernel
theorem sourceP768L27538S24O0 : source (768,27538,24,0) = some P768L27538S24O0.box := by decide +kernel
theorem sourceP768L27538S25O0 : source (768,27538,25,0) = some P768L27538S25O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27538,3,0) ∨ k = (768,27538,4,0) ∨ k = (768,27538,5,0) ∨ k = (768,27538,6,0) ∨ k = (768,27538,7,0) ∨ k = (768,27538,8,0) ∨ k = (768,27538,9,0) ∨ k = (768,27538,14,0) ∨ k = (768,27538,15,0) ∨ k = (768,27538,16,0) ∨ k = (768,27538,17,0) ∨ k = (768,27538,20,0) ∨ k = (768,27538,22,0) ∨ k = (768,27538,23,0) ∨ k = (768,27538,24,0) ∨ k = (768,27538,25,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27538S3O0.box = b := Option.some.inj (sourceP768L27538S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0119.rowP768L27538S3O0 p w inside
  · subst k
    have same : P768L27538S4O0.box = b := Option.some.inj (sourceP768L27538S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0119.rowP768L27538S4O0 p w inside
  · subst k
    have same : P768L27538S5O0.box = b := Option.some.inj (sourceP768L27538S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0119.rowP768L27538S5O0 p w inside
  · subst k
    have same : P768L27538S6O0.box = b := Option.some.inj (sourceP768L27538S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0119.rowP768L27538S6O0 p w inside
  · subst k
    have same : P768L27538S7O0.box = b := Option.some.inj (sourceP768L27538S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0119.rowP768L27538S7O0 p w inside
  · subst k
    have same : P768L27538S8O0.box = b := Option.some.inj (sourceP768L27538S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0119.rowP768L27538S8O0 p w inside
  · subst k
    have same : P768L27538S9O0.box = b := Option.some.inj (sourceP768L27538S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0119.rowP768L27538S9O0 p w inside
  · subst k
    have same : P768L27538S14O0.box = b := Option.some.inj (sourceP768L27538S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0119.rowP768L27538S14O0 p w inside
  · subst k
    have same : P768L27538S15O0.box = b := Option.some.inj (sourceP768L27538S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0119.rowP768L27538S15O0 p w inside
  · subst k
    have same : P768L27538S16O0.box = b := Option.some.inj (sourceP768L27538S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0119.rowP768L27538S16O0 p w inside
  · subst k
    have same : P768L27538S17O0.box = b := Option.some.inj (sourceP768L27538S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0119.rowP768L27538S17O0 p w inside
  · subst k
    have same : P768L27538S20O0.box = b := Option.some.inj (sourceP768L27538S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0119.rowP768L27538S20O0 p w inside
  · subst k
    have same : P768L27538S22O0.box = b := Option.some.inj (sourceP768L27538S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0119.rowP768L27538S22O0 p w inside
  · subst k
    have same : P768L27538S23O0.box = b := Option.some.inj (sourceP768L27538S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0119.rowP768L27538S23O0 p w inside
  · subst k
    have same : P768L27538S24O0.box = b := Option.some.inj (sourceP768L27538S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0119.rowP768L27538S24O0 p w inside
  · subst k
    have same : P768L27538S25O0.box = b := Option.some.inj (sourceP768L27538S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0119.rowP768L27538S25O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0119
