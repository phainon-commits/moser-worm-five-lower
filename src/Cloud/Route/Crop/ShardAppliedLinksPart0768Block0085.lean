import Cloud.Route.Crop.AppliedLinksPart0768Block0085
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0085
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27164,1,0),P768L27164S1O0.box),((768,27164,3,0),P768L27164S3O0.box),((768,27167,1,0),P768L27167S1O0.box),((768,27170,1,0),P768L27170S1O0.box),((768,27170,2,0),P768L27170S2O0.box),((768,27170,3,0),P768L27170S3O0.box),((768,27196,0,0),P768L27196S0O0.box),((768,27196,5,0),P768L27196S5O0.box),((768,27196,6,0),P768L27196S6O0.box),((768,27196,9,0),P768L27196S9O0.box),((768,27196,13,0),P768L27196S13O0.box),((768,27197,2,0),P768L27197S2O0.box),((768,27197,5,0),P768L27197S5O0.box),((768,27197,13,0),P768L27197S13O0.box),((768,27197,14,0),P768L27197S14O0.box),((768,27197,15,0),P768L27197S15O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27164S1O0 : source (768,27164,1,0) = some P768L27164S1O0.box := by decide +kernel
theorem sourceP768L27164S3O0 : source (768,27164,3,0) = some P768L27164S3O0.box := by decide +kernel
theorem sourceP768L27167S1O0 : source (768,27167,1,0) = some P768L27167S1O0.box := by decide +kernel
theorem sourceP768L27170S1O0 : source (768,27170,1,0) = some P768L27170S1O0.box := by decide +kernel
theorem sourceP768L27170S2O0 : source (768,27170,2,0) = some P768L27170S2O0.box := by decide +kernel
theorem sourceP768L27170S3O0 : source (768,27170,3,0) = some P768L27170S3O0.box := by decide +kernel
theorem sourceP768L27196S0O0 : source (768,27196,0,0) = some P768L27196S0O0.box := by decide +kernel
theorem sourceP768L27196S5O0 : source (768,27196,5,0) = some P768L27196S5O0.box := by decide +kernel
theorem sourceP768L27196S6O0 : source (768,27196,6,0) = some P768L27196S6O0.box := by decide +kernel
theorem sourceP768L27196S9O0 : source (768,27196,9,0) = some P768L27196S9O0.box := by decide +kernel
theorem sourceP768L27196S13O0 : source (768,27196,13,0) = some P768L27196S13O0.box := by decide +kernel
theorem sourceP768L27197S2O0 : source (768,27197,2,0) = some P768L27197S2O0.box := by decide +kernel
theorem sourceP768L27197S5O0 : source (768,27197,5,0) = some P768L27197S5O0.box := by decide +kernel
theorem sourceP768L27197S13O0 : source (768,27197,13,0) = some P768L27197S13O0.box := by decide +kernel
theorem sourceP768L27197S14O0 : source (768,27197,14,0) = some P768L27197S14O0.box := by decide +kernel
theorem sourceP768L27197S15O0 : source (768,27197,15,0) = some P768L27197S15O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27164,1,0) ∨ k = (768,27164,3,0) ∨ k = (768,27167,1,0) ∨ k = (768,27170,1,0) ∨ k = (768,27170,2,0) ∨ k = (768,27170,3,0) ∨ k = (768,27196,0,0) ∨ k = (768,27196,5,0) ∨ k = (768,27196,6,0) ∨ k = (768,27196,9,0) ∨ k = (768,27196,13,0) ∨ k = (768,27197,2,0) ∨ k = (768,27197,5,0) ∨ k = (768,27197,13,0) ∨ k = (768,27197,14,0) ∨ k = (768,27197,15,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27164S1O0.box = b := Option.some.inj (sourceP768L27164S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0085.rowP768L27164S1O0 p w inside
  · subst k
    have same : P768L27164S3O0.box = b := Option.some.inj (sourceP768L27164S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0085.rowP768L27164S3O0 p w inside
  · subst k
    have same : P768L27167S1O0.box = b := Option.some.inj (sourceP768L27167S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0085.rowP768L27167S1O0 p w inside
  · subst k
    have same : P768L27170S1O0.box = b := Option.some.inj (sourceP768L27170S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0085.rowP768L27170S1O0 p w inside
  · subst k
    have same : P768L27170S2O0.box = b := Option.some.inj (sourceP768L27170S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0085.rowP768L27170S2O0 p w inside
  · subst k
    have same : P768L27170S3O0.box = b := Option.some.inj (sourceP768L27170S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0085.rowP768L27170S3O0 p w inside
  · subst k
    have same : P768L27196S0O0.box = b := Option.some.inj (sourceP768L27196S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0085.rowP768L27196S0O0 p w inside
  · subst k
    have same : P768L27196S5O0.box = b := Option.some.inj (sourceP768L27196S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0085.rowP768L27196S5O0 p w inside
  · subst k
    have same : P768L27196S6O0.box = b := Option.some.inj (sourceP768L27196S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0085.rowP768L27196S6O0 p w inside
  · subst k
    have same : P768L27196S9O0.box = b := Option.some.inj (sourceP768L27196S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0085.rowP768L27196S9O0 p w inside
  · subst k
    have same : P768L27196S13O0.box = b := Option.some.inj (sourceP768L27196S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0085.rowP768L27196S13O0 p w inside
  · subst k
    have same : P768L27197S2O0.box = b := Option.some.inj (sourceP768L27197S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0085.rowP768L27197S2O0 p w inside
  · subst k
    have same : P768L27197S5O0.box = b := Option.some.inj (sourceP768L27197S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0085.rowP768L27197S5O0 p w inside
  · subst k
    have same : P768L27197S13O0.box = b := Option.some.inj (sourceP768L27197S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0085.rowP768L27197S13O0 p w inside
  · subst k
    have same : P768L27197S14O0.box = b := Option.some.inj (sourceP768L27197S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0085.rowP768L27197S14O0 p w inside
  · subst k
    have same : P768L27197S15O0.box = b := Option.some.inj (sourceP768L27197S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0085.rowP768L27197S15O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0085
