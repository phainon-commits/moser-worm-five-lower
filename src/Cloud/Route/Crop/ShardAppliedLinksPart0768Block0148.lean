import Cloud.Route.Crop.AppliedLinksPart0768Block0148
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0148
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27678,16,0),P768L27678S16O0.box),((768,27678,17,0),P768L27678S17O0.box),((768,27678,22,0),P768L27678S22O0.box),((768,27678,23,0),P768L27678S23O0.box),((768,27678,24,0),P768L27678S24O0.box),((768,27678,25,0),P768L27678S25O0.box),((768,27678,30,0),P768L27678S30O0.box),((768,27678,31,0),P768L27678S31O0.box),((768,27678,35,0),P768L27678S35O0.box),((768,27678,36,0),P768L27678S36O0.box),((768,27678,37,0),P768L27678S37O0.box),((768,27679,1,0),P768L27679S1O0.box),((768,27679,2,0),P768L27679S2O0.box),((768,27679,3,0),P768L27679S3O0.box),((768,27679,4,0),P768L27679S4O0.box),((768,27679,5,0),P768L27679S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27678S16O0 : source (768,27678,16,0) = some P768L27678S16O0.box := by decide +kernel
theorem sourceP768L27678S17O0 : source (768,27678,17,0) = some P768L27678S17O0.box := by decide +kernel
theorem sourceP768L27678S22O0 : source (768,27678,22,0) = some P768L27678S22O0.box := by decide +kernel
theorem sourceP768L27678S23O0 : source (768,27678,23,0) = some P768L27678S23O0.box := by decide +kernel
theorem sourceP768L27678S24O0 : source (768,27678,24,0) = some P768L27678S24O0.box := by decide +kernel
theorem sourceP768L27678S25O0 : source (768,27678,25,0) = some P768L27678S25O0.box := by decide +kernel
theorem sourceP768L27678S30O0 : source (768,27678,30,0) = some P768L27678S30O0.box := by decide +kernel
theorem sourceP768L27678S31O0 : source (768,27678,31,0) = some P768L27678S31O0.box := by decide +kernel
theorem sourceP768L27678S35O0 : source (768,27678,35,0) = some P768L27678S35O0.box := by decide +kernel
theorem sourceP768L27678S36O0 : source (768,27678,36,0) = some P768L27678S36O0.box := by decide +kernel
theorem sourceP768L27678S37O0 : source (768,27678,37,0) = some P768L27678S37O0.box := by decide +kernel
theorem sourceP768L27679S1O0 : source (768,27679,1,0) = some P768L27679S1O0.box := by decide +kernel
theorem sourceP768L27679S2O0 : source (768,27679,2,0) = some P768L27679S2O0.box := by decide +kernel
theorem sourceP768L27679S3O0 : source (768,27679,3,0) = some P768L27679S3O0.box := by decide +kernel
theorem sourceP768L27679S4O0 : source (768,27679,4,0) = some P768L27679S4O0.box := by decide +kernel
theorem sourceP768L27679S5O0 : source (768,27679,5,0) = some P768L27679S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27678,16,0) ∨ k = (768,27678,17,0) ∨ k = (768,27678,22,0) ∨ k = (768,27678,23,0) ∨ k = (768,27678,24,0) ∨ k = (768,27678,25,0) ∨ k = (768,27678,30,0) ∨ k = (768,27678,31,0) ∨ k = (768,27678,35,0) ∨ k = (768,27678,36,0) ∨ k = (768,27678,37,0) ∨ k = (768,27679,1,0) ∨ k = (768,27679,2,0) ∨ k = (768,27679,3,0) ∨ k = (768,27679,4,0) ∨ k = (768,27679,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27678S16O0.box = b := Option.some.inj (sourceP768L27678S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0148.rowP768L27678S16O0 p w inside
  · subst k
    have same : P768L27678S17O0.box = b := Option.some.inj (sourceP768L27678S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0148.rowP768L27678S17O0 p w inside
  · subst k
    have same : P768L27678S22O0.box = b := Option.some.inj (sourceP768L27678S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0148.rowP768L27678S22O0 p w inside
  · subst k
    have same : P768L27678S23O0.box = b := Option.some.inj (sourceP768L27678S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0148.rowP768L27678S23O0 p w inside
  · subst k
    have same : P768L27678S24O0.box = b := Option.some.inj (sourceP768L27678S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0148.rowP768L27678S24O0 p w inside
  · subst k
    have same : P768L27678S25O0.box = b := Option.some.inj (sourceP768L27678S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0148.rowP768L27678S25O0 p w inside
  · subst k
    have same : P768L27678S30O0.box = b := Option.some.inj (sourceP768L27678S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0148.rowP768L27678S30O0 p w inside
  · subst k
    have same : P768L27678S31O0.box = b := Option.some.inj (sourceP768L27678S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0148.rowP768L27678S31O0 p w inside
  · subst k
    have same : P768L27678S35O0.box = b := Option.some.inj (sourceP768L27678S35O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0148.rowP768L27678S35O0 p w inside
  · subst k
    have same : P768L27678S36O0.box = b := Option.some.inj (sourceP768L27678S36O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0148.rowP768L27678S36O0 p w inside
  · subst k
    have same : P768L27678S37O0.box = b := Option.some.inj (sourceP768L27678S37O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0148.rowP768L27678S37O0 p w inside
  · subst k
    have same : P768L27679S1O0.box = b := Option.some.inj (sourceP768L27679S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0148.rowP768L27679S1O0 p w inside
  · subst k
    have same : P768L27679S2O0.box = b := Option.some.inj (sourceP768L27679S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0148.rowP768L27679S2O0 p w inside
  · subst k
    have same : P768L27679S3O0.box = b := Option.some.inj (sourceP768L27679S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0148.rowP768L27679S3O0 p w inside
  · subst k
    have same : P768L27679S4O0.box = b := Option.some.inj (sourceP768L27679S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0148.rowP768L27679S4O0 p w inside
  · subst k
    have same : P768L27679S5O0.box = b := Option.some.inj (sourceP768L27679S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0148.rowP768L27679S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0148
