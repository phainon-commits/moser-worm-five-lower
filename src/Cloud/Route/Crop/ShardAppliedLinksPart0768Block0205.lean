import Cloud.Route.Crop.AppliedLinksPart0768Block0205
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0205
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,29796,15,0),P768L29796S15O0.box),((768,29796,16,0),P768L29796S16O0.box),((768,29797,2,0),P768L29797S2O0.box),((768,29797,11,0),P768L29797S11O0.box),((768,29797,13,0),P768L29797S13O0.box),((768,29797,14,0),P768L29797S14O0.box),((768,29797,19,0),P768L29797S19O0.box),((768,29797,20,0),P768L29797S20O0.box),((768,29798,1,0),P768L29798S1O0.box),((768,29798,11,0),P768L29798S11O0.box),((768,29798,12,0),P768L29798S12O0.box),((768,29798,13,0),P768L29798S13O0.box),((768,29798,14,0),P768L29798S14O0.box),((768,29798,19,0),P768L29798S19O0.box),((768,29798,20,0),P768L29798S20O0.box),((768,29799,5,0),P768L29799S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L29796S15O0 : source (768,29796,15,0) = some P768L29796S15O0.box := by decide +kernel
theorem sourceP768L29796S16O0 : source (768,29796,16,0) = some P768L29796S16O0.box := by decide +kernel
theorem sourceP768L29797S2O0 : source (768,29797,2,0) = some P768L29797S2O0.box := by decide +kernel
theorem sourceP768L29797S11O0 : source (768,29797,11,0) = some P768L29797S11O0.box := by decide +kernel
theorem sourceP768L29797S13O0 : source (768,29797,13,0) = some P768L29797S13O0.box := by decide +kernel
theorem sourceP768L29797S14O0 : source (768,29797,14,0) = some P768L29797S14O0.box := by decide +kernel
theorem sourceP768L29797S19O0 : source (768,29797,19,0) = some P768L29797S19O0.box := by decide +kernel
theorem sourceP768L29797S20O0 : source (768,29797,20,0) = some P768L29797S20O0.box := by decide +kernel
theorem sourceP768L29798S1O0 : source (768,29798,1,0) = some P768L29798S1O0.box := by decide +kernel
theorem sourceP768L29798S11O0 : source (768,29798,11,0) = some P768L29798S11O0.box := by decide +kernel
theorem sourceP768L29798S12O0 : source (768,29798,12,0) = some P768L29798S12O0.box := by decide +kernel
theorem sourceP768L29798S13O0 : source (768,29798,13,0) = some P768L29798S13O0.box := by decide +kernel
theorem sourceP768L29798S14O0 : source (768,29798,14,0) = some P768L29798S14O0.box := by decide +kernel
theorem sourceP768L29798S19O0 : source (768,29798,19,0) = some P768L29798S19O0.box := by decide +kernel
theorem sourceP768L29798S20O0 : source (768,29798,20,0) = some P768L29798S20O0.box := by decide +kernel
theorem sourceP768L29799S5O0 : source (768,29799,5,0) = some P768L29799S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,29796,15,0) ∨ k = (768,29796,16,0) ∨ k = (768,29797,2,0) ∨ k = (768,29797,11,0) ∨ k = (768,29797,13,0) ∨ k = (768,29797,14,0) ∨ k = (768,29797,19,0) ∨ k = (768,29797,20,0) ∨ k = (768,29798,1,0) ∨ k = (768,29798,11,0) ∨ k = (768,29798,12,0) ∨ k = (768,29798,13,0) ∨ k = (768,29798,14,0) ∨ k = (768,29798,19,0) ∨ k = (768,29798,20,0) ∨ k = (768,29799,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L29796S15O0.box = b := Option.some.inj (sourceP768L29796S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0205.rowP768L29796S15O0 p w inside
  · subst k
    have same : P768L29796S16O0.box = b := Option.some.inj (sourceP768L29796S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0205.rowP768L29796S16O0 p w inside
  · subst k
    have same : P768L29797S2O0.box = b := Option.some.inj (sourceP768L29797S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0205.rowP768L29797S2O0 p w inside
  · subst k
    have same : P768L29797S11O0.box = b := Option.some.inj (sourceP768L29797S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0205.rowP768L29797S11O0 p w inside
  · subst k
    have same : P768L29797S13O0.box = b := Option.some.inj (sourceP768L29797S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0205.rowP768L29797S13O0 p w inside
  · subst k
    have same : P768L29797S14O0.box = b := Option.some.inj (sourceP768L29797S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0205.rowP768L29797S14O0 p w inside
  · subst k
    have same : P768L29797S19O0.box = b := Option.some.inj (sourceP768L29797S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0205.rowP768L29797S19O0 p w inside
  · subst k
    have same : P768L29797S20O0.box = b := Option.some.inj (sourceP768L29797S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0205.rowP768L29797S20O0 p w inside
  · subst k
    have same : P768L29798S1O0.box = b := Option.some.inj (sourceP768L29798S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0205.rowP768L29798S1O0 p w inside
  · subst k
    have same : P768L29798S11O0.box = b := Option.some.inj (sourceP768L29798S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0205.rowP768L29798S11O0 p w inside
  · subst k
    have same : P768L29798S12O0.box = b := Option.some.inj (sourceP768L29798S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0205.rowP768L29798S12O0 p w inside
  · subst k
    have same : P768L29798S13O0.box = b := Option.some.inj (sourceP768L29798S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0205.rowP768L29798S13O0 p w inside
  · subst k
    have same : P768L29798S14O0.box = b := Option.some.inj (sourceP768L29798S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0205.rowP768L29798S14O0 p w inside
  · subst k
    have same : P768L29798S19O0.box = b := Option.some.inj (sourceP768L29798S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0205.rowP768L29798S19O0 p w inside
  · subst k
    have same : P768L29798S20O0.box = b := Option.some.inj (sourceP768L29798S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0205.rowP768L29798S20O0 p w inside
  · subst k
    have same : P768L29799S5O0.box = b := Option.some.inj (sourceP768L29799S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0205.rowP768L29799S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0205
