import Cloud.Route.Crop.AppliedLinksPart0768Block0192
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0192
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,29202,11,0),P768L29202S11O0.box),((768,29202,13,0),P768L29202S13O0.box),((768,29208,9,0),P768L29208S9O0.box),((768,29233,5,0),P768L29233S5O0.box),((768,29234,0,0),P768L29234S0O0.box),((768,29234,2,0),P768L29234S2O0.box),((768,29234,5,0),P768L29234S5O0.box),((768,29234,11,0),P768L29234S11O0.box),((768,29235,3,0),P768L29235S3O0.box),((768,29236,1,0),P768L29236S1O0.box),((768,29236,2,0),P768L29236S2O0.box),((768,29236,4,0),P768L29236S4O0.box),((768,29245,15,0),P768L29245S15O0.box),((768,29245,16,0),P768L29245S16O0.box),((768,29245,19,0),P768L29245S19O0.box),((768,29249,11,0),P768L29249S11O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L29202S11O0 : source (768,29202,11,0) = some P768L29202S11O0.box := by decide +kernel
theorem sourceP768L29202S13O0 : source (768,29202,13,0) = some P768L29202S13O0.box := by decide +kernel
theorem sourceP768L29208S9O0 : source (768,29208,9,0) = some P768L29208S9O0.box := by decide +kernel
theorem sourceP768L29233S5O0 : source (768,29233,5,0) = some P768L29233S5O0.box := by decide +kernel
theorem sourceP768L29234S0O0 : source (768,29234,0,0) = some P768L29234S0O0.box := by decide +kernel
theorem sourceP768L29234S2O0 : source (768,29234,2,0) = some P768L29234S2O0.box := by decide +kernel
theorem sourceP768L29234S5O0 : source (768,29234,5,0) = some P768L29234S5O0.box := by decide +kernel
theorem sourceP768L29234S11O0 : source (768,29234,11,0) = some P768L29234S11O0.box := by decide +kernel
theorem sourceP768L29235S3O0 : source (768,29235,3,0) = some P768L29235S3O0.box := by decide +kernel
theorem sourceP768L29236S1O0 : source (768,29236,1,0) = some P768L29236S1O0.box := by decide +kernel
theorem sourceP768L29236S2O0 : source (768,29236,2,0) = some P768L29236S2O0.box := by decide +kernel
theorem sourceP768L29236S4O0 : source (768,29236,4,0) = some P768L29236S4O0.box := by decide +kernel
theorem sourceP768L29245S15O0 : source (768,29245,15,0) = some P768L29245S15O0.box := by decide +kernel
theorem sourceP768L29245S16O0 : source (768,29245,16,0) = some P768L29245S16O0.box := by decide +kernel
theorem sourceP768L29245S19O0 : source (768,29245,19,0) = some P768L29245S19O0.box := by decide +kernel
theorem sourceP768L29249S11O0 : source (768,29249,11,0) = some P768L29249S11O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,29202,11,0) ∨ k = (768,29202,13,0) ∨ k = (768,29208,9,0) ∨ k = (768,29233,5,0) ∨ k = (768,29234,0,0) ∨ k = (768,29234,2,0) ∨ k = (768,29234,5,0) ∨ k = (768,29234,11,0) ∨ k = (768,29235,3,0) ∨ k = (768,29236,1,0) ∨ k = (768,29236,2,0) ∨ k = (768,29236,4,0) ∨ k = (768,29245,15,0) ∨ k = (768,29245,16,0) ∨ k = (768,29245,19,0) ∨ k = (768,29249,11,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L29202S11O0.box = b := Option.some.inj (sourceP768L29202S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0192.rowP768L29202S11O0 p w inside
  · subst k
    have same : P768L29202S13O0.box = b := Option.some.inj (sourceP768L29202S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0192.rowP768L29202S13O0 p w inside
  · subst k
    have same : P768L29208S9O0.box = b := Option.some.inj (sourceP768L29208S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0192.rowP768L29208S9O0 p w inside
  · subst k
    have same : P768L29233S5O0.box = b := Option.some.inj (sourceP768L29233S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0192.rowP768L29233S5O0 p w inside
  · subst k
    have same : P768L29234S0O0.box = b := Option.some.inj (sourceP768L29234S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0192.rowP768L29234S0O0 p w inside
  · subst k
    have same : P768L29234S2O0.box = b := Option.some.inj (sourceP768L29234S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0192.rowP768L29234S2O0 p w inside
  · subst k
    have same : P768L29234S5O0.box = b := Option.some.inj (sourceP768L29234S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0192.rowP768L29234S5O0 p w inside
  · subst k
    have same : P768L29234S11O0.box = b := Option.some.inj (sourceP768L29234S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0192.rowP768L29234S11O0 p w inside
  · subst k
    have same : P768L29235S3O0.box = b := Option.some.inj (sourceP768L29235S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0192.rowP768L29235S3O0 p w inside
  · subst k
    have same : P768L29236S1O0.box = b := Option.some.inj (sourceP768L29236S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0192.rowP768L29236S1O0 p w inside
  · subst k
    have same : P768L29236S2O0.box = b := Option.some.inj (sourceP768L29236S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0192.rowP768L29236S2O0 p w inside
  · subst k
    have same : P768L29236S4O0.box = b := Option.some.inj (sourceP768L29236S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0192.rowP768L29236S4O0 p w inside
  · subst k
    have same : P768L29245S15O0.box = b := Option.some.inj (sourceP768L29245S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0192.rowP768L29245S15O0 p w inside
  · subst k
    have same : P768L29245S16O0.box = b := Option.some.inj (sourceP768L29245S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0192.rowP768L29245S16O0 p w inside
  · subst k
    have same : P768L29245S19O0.box = b := Option.some.inj (sourceP768L29245S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0192.rowP768L29245S19O0 p w inside
  · subst k
    have same : P768L29249S11O0.box = b := Option.some.inj (sourceP768L29249S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0192.rowP768L29249S11O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0192
