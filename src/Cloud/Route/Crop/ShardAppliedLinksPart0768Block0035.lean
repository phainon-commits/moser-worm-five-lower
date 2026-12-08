import Cloud.Route.Crop.AppliedLinksPart0768Block0035
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0035
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,19186,0,0),P768L19186S0O0.box),((768,19186,1,0),P768L19186S1O0.box),((768,19186,2,0),P768L19186S2O0.box),((768,19186,3,0),P768L19186S3O0.box),((768,19194,0,0),P768L19194S0O0.box),((768,19194,1,0),P768L19194S1O0.box),((768,19194,2,0),P768L19194S2O0.box),((768,19206,0,0),P768L19206S0O0.box),((768,19206,1,0),P768L19206S1O0.box),((768,19206,2,0),P768L19206S2O0.box),((768,19206,3,0),P768L19206S3O0.box),((768,19206,4,0),P768L19206S4O0.box),((768,19206,5,0),P768L19206S5O0.box),((768,19238,0,0),P768L19238S0O0.box),((768,19241,0,0),P768L19241S0O0.box),((768,19241,2,0),P768L19241S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L19186S0O0 : source (768,19186,0,0) = some P768L19186S0O0.box := by decide +kernel
theorem sourceP768L19186S1O0 : source (768,19186,1,0) = some P768L19186S1O0.box := by decide +kernel
theorem sourceP768L19186S2O0 : source (768,19186,2,0) = some P768L19186S2O0.box := by decide +kernel
theorem sourceP768L19186S3O0 : source (768,19186,3,0) = some P768L19186S3O0.box := by decide +kernel
theorem sourceP768L19194S0O0 : source (768,19194,0,0) = some P768L19194S0O0.box := by decide +kernel
theorem sourceP768L19194S1O0 : source (768,19194,1,0) = some P768L19194S1O0.box := by decide +kernel
theorem sourceP768L19194S2O0 : source (768,19194,2,0) = some P768L19194S2O0.box := by decide +kernel
theorem sourceP768L19206S0O0 : source (768,19206,0,0) = some P768L19206S0O0.box := by decide +kernel
theorem sourceP768L19206S1O0 : source (768,19206,1,0) = some P768L19206S1O0.box := by decide +kernel
theorem sourceP768L19206S2O0 : source (768,19206,2,0) = some P768L19206S2O0.box := by decide +kernel
theorem sourceP768L19206S3O0 : source (768,19206,3,0) = some P768L19206S3O0.box := by decide +kernel
theorem sourceP768L19206S4O0 : source (768,19206,4,0) = some P768L19206S4O0.box := by decide +kernel
theorem sourceP768L19206S5O0 : source (768,19206,5,0) = some P768L19206S5O0.box := by decide +kernel
theorem sourceP768L19238S0O0 : source (768,19238,0,0) = some P768L19238S0O0.box := by decide +kernel
theorem sourceP768L19241S0O0 : source (768,19241,0,0) = some P768L19241S0O0.box := by decide +kernel
theorem sourceP768L19241S2O0 : source (768,19241,2,0) = some P768L19241S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,19186,0,0) ∨ k = (768,19186,1,0) ∨ k = (768,19186,2,0) ∨ k = (768,19186,3,0) ∨ k = (768,19194,0,0) ∨ k = (768,19194,1,0) ∨ k = (768,19194,2,0) ∨ k = (768,19206,0,0) ∨ k = (768,19206,1,0) ∨ k = (768,19206,2,0) ∨ k = (768,19206,3,0) ∨ k = (768,19206,4,0) ∨ k = (768,19206,5,0) ∨ k = (768,19238,0,0) ∨ k = (768,19241,0,0) ∨ k = (768,19241,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L19186S0O0.box = b := Option.some.inj (sourceP768L19186S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0035.rowP768L19186S0O0 p w inside
  · subst k
    have same : P768L19186S1O0.box = b := Option.some.inj (sourceP768L19186S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0035.rowP768L19186S1O0 p w inside
  · subst k
    have same : P768L19186S2O0.box = b := Option.some.inj (sourceP768L19186S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0035.rowP768L19186S2O0 p w inside
  · subst k
    have same : P768L19186S3O0.box = b := Option.some.inj (sourceP768L19186S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0035.rowP768L19186S3O0 p w inside
  · subst k
    have same : P768L19194S0O0.box = b := Option.some.inj (sourceP768L19194S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0035.rowP768L19194S0O0 p w inside
  · subst k
    have same : P768L19194S1O0.box = b := Option.some.inj (sourceP768L19194S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0035.rowP768L19194S1O0 p w inside
  · subst k
    have same : P768L19194S2O0.box = b := Option.some.inj (sourceP768L19194S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0035.rowP768L19194S2O0 p w inside
  · subst k
    have same : P768L19206S0O0.box = b := Option.some.inj (sourceP768L19206S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0035.rowP768L19206S0O0 p w inside
  · subst k
    have same : P768L19206S1O0.box = b := Option.some.inj (sourceP768L19206S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0035.rowP768L19206S1O0 p w inside
  · subst k
    have same : P768L19206S2O0.box = b := Option.some.inj (sourceP768L19206S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0035.rowP768L19206S2O0 p w inside
  · subst k
    have same : P768L19206S3O0.box = b := Option.some.inj (sourceP768L19206S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0035.rowP768L19206S3O0 p w inside
  · subst k
    have same : P768L19206S4O0.box = b := Option.some.inj (sourceP768L19206S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0035.rowP768L19206S4O0 p w inside
  · subst k
    have same : P768L19206S5O0.box = b := Option.some.inj (sourceP768L19206S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0035.rowP768L19206S5O0 p w inside
  · subst k
    have same : P768L19238S0O0.box = b := Option.some.inj (sourceP768L19238S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0035.rowP768L19238S0O0 p w inside
  · subst k
    have same : P768L19241S0O0.box = b := Option.some.inj (sourceP768L19241S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0035.rowP768L19241S0O0 p w inside
  · subst k
    have same : P768L19241S2O0.box = b := Option.some.inj (sourceP768L19241S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0035.rowP768L19241S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0035
