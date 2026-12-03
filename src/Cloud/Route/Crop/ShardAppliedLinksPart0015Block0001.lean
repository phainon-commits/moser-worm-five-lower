import Cloud.Route.Crop.AppliedLinksPart0015Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0015Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((15,761,11,0),P15L761S11O0.box),((15,761,12,0),P15L761S12O0.box),((15,761,13,0),P15L761S13O0.box),((15,761,14,0),P15L761S14O0.box),((15,761,15,0),P15L761S15O0.box),((15,761,16,0),P15L761S16O0.box),((15,761,19,0),P15L761S19O0.box),((15,761,20,0),P15L761S20O0.box),((15,761,23,0),P15L761S23O0.box),((15,761,24,0),P15L761S24O0.box),((15,761,26,0),P15L761S26O0.box),((15,761,27,0),P15L761S27O0.box),((15,761,29,0),P15L761S29O0.box),((15,761,30,0),P15L761S30O0.box),((15,761,33,0),P15L761S33O0.box),((15,761,34,0),P15L761S34O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP15L761S11O0 : source (15,761,11,0) = some P15L761S11O0.box := by decide +kernel
theorem sourceP15L761S12O0 : source (15,761,12,0) = some P15L761S12O0.box := by decide +kernel
theorem sourceP15L761S13O0 : source (15,761,13,0) = some P15L761S13O0.box := by decide +kernel
theorem sourceP15L761S14O0 : source (15,761,14,0) = some P15L761S14O0.box := by decide +kernel
theorem sourceP15L761S15O0 : source (15,761,15,0) = some P15L761S15O0.box := by decide +kernel
theorem sourceP15L761S16O0 : source (15,761,16,0) = some P15L761S16O0.box := by decide +kernel
theorem sourceP15L761S19O0 : source (15,761,19,0) = some P15L761S19O0.box := by decide +kernel
theorem sourceP15L761S20O0 : source (15,761,20,0) = some P15L761S20O0.box := by decide +kernel
theorem sourceP15L761S23O0 : source (15,761,23,0) = some P15L761S23O0.box := by decide +kernel
theorem sourceP15L761S24O0 : source (15,761,24,0) = some P15L761S24O0.box := by decide +kernel
theorem sourceP15L761S26O0 : source (15,761,26,0) = some P15L761S26O0.box := by decide +kernel
theorem sourceP15L761S27O0 : source (15,761,27,0) = some P15L761S27O0.box := by decide +kernel
theorem sourceP15L761S29O0 : source (15,761,29,0) = some P15L761S29O0.box := by decide +kernel
theorem sourceP15L761S30O0 : source (15,761,30,0) = some P15L761S30O0.box := by decide +kernel
theorem sourceP15L761S33O0 : source (15,761,33,0) = some P15L761S33O0.box := by decide +kernel
theorem sourceP15L761S34O0 : source (15,761,34,0) = some P15L761S34O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (15,761,11,0) ∨ k = (15,761,12,0) ∨ k = (15,761,13,0) ∨ k = (15,761,14,0) ∨ k = (15,761,15,0) ∨ k = (15,761,16,0) ∨ k = (15,761,19,0) ∨ k = (15,761,20,0) ∨ k = (15,761,23,0) ∨ k = (15,761,24,0) ∨ k = (15,761,26,0) ∨ k = (15,761,27,0) ∨ k = (15,761,29,0) ∨ k = (15,761,30,0) ∨ k = (15,761,33,0) ∨ k = (15,761,34,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0015.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P15L761S11O0.box = b := Option.some.inj (sourceP15L761S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0001.rowP15L761S11O0 p w inside
  · subst k
    have same : P15L761S12O0.box = b := Option.some.inj (sourceP15L761S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0001.rowP15L761S12O0 p w inside
  · subst k
    have same : P15L761S13O0.box = b := Option.some.inj (sourceP15L761S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0001.rowP15L761S13O0 p w inside
  · subst k
    have same : P15L761S14O0.box = b := Option.some.inj (sourceP15L761S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0001.rowP15L761S14O0 p w inside
  · subst k
    have same : P15L761S15O0.box = b := Option.some.inj (sourceP15L761S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0001.rowP15L761S15O0 p w inside
  · subst k
    have same : P15L761S16O0.box = b := Option.some.inj (sourceP15L761S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0001.rowP15L761S16O0 p w inside
  · subst k
    have same : P15L761S19O0.box = b := Option.some.inj (sourceP15L761S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0001.rowP15L761S19O0 p w inside
  · subst k
    have same : P15L761S20O0.box = b := Option.some.inj (sourceP15L761S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0001.rowP15L761S20O0 p w inside
  · subst k
    have same : P15L761S23O0.box = b := Option.some.inj (sourceP15L761S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0001.rowP15L761S23O0 p w inside
  · subst k
    have same : P15L761S24O0.box = b := Option.some.inj (sourceP15L761S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0001.rowP15L761S24O0 p w inside
  · subst k
    have same : P15L761S26O0.box = b := Option.some.inj (sourceP15L761S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0001.rowP15L761S26O0 p w inside
  · subst k
    have same : P15L761S27O0.box = b := Option.some.inj (sourceP15L761S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0001.rowP15L761S27O0 p w inside
  · subst k
    have same : P15L761S29O0.box = b := Option.some.inj (sourceP15L761S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0001.rowP15L761S29O0 p w inside
  · subst k
    have same : P15L761S30O0.box = b := Option.some.inj (sourceP15L761S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0001.rowP15L761S30O0 p w inside
  · subst k
    have same : P15L761S33O0.box = b := Option.some.inj (sourceP15L761S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0001.rowP15L761S33O0 p w inside
  · subst k
    have same : P15L761S34O0.box = b := Option.some.inj (sourceP15L761S34O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0001.rowP15L761S34O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0015Block0001
