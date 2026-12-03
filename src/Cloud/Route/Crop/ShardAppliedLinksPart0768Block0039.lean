import Cloud.Route.Crop.AppliedLinksPart0768Block0039
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0039
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,23159,26,0),P768L23159S26O0.box),((768,23159,27,0),P768L23159S27O0.box),((768,23167,0,0),P768L23167S0O0.box),((768,23167,1,0),P768L23167S1O0.box),((768,23167,2,0),P768L23167S2O0.box),((768,23167,3,0),P768L23167S3O0.box),((768,23167,4,0),P768L23167S4O0.box),((768,23167,6,0),P768L23167S6O0.box),((768,23180,0,0),P768L23180S0O0.box),((768,23180,1,0),P768L23180S1O0.box),((768,23180,2,0),P768L23180S2O0.box),((768,23180,3,0),P768L23180S3O0.box),((768,23180,5,0),P768L23180S5O0.box),((768,23180,6,0),P768L23180S6O0.box),((768,23180,7,0),P768L23180S7O0.box),((768,23180,9,0),P768L23180S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L23159S26O0 : source (768,23159,26,0) = some P768L23159S26O0.box := by decide +kernel
theorem sourceP768L23159S27O0 : source (768,23159,27,0) = some P768L23159S27O0.box := by decide +kernel
theorem sourceP768L23167S0O0 : source (768,23167,0,0) = some P768L23167S0O0.box := by decide +kernel
theorem sourceP768L23167S1O0 : source (768,23167,1,0) = some P768L23167S1O0.box := by decide +kernel
theorem sourceP768L23167S2O0 : source (768,23167,2,0) = some P768L23167S2O0.box := by decide +kernel
theorem sourceP768L23167S3O0 : source (768,23167,3,0) = some P768L23167S3O0.box := by decide +kernel
theorem sourceP768L23167S4O0 : source (768,23167,4,0) = some P768L23167S4O0.box := by decide +kernel
theorem sourceP768L23167S6O0 : source (768,23167,6,0) = some P768L23167S6O0.box := by decide +kernel
theorem sourceP768L23180S0O0 : source (768,23180,0,0) = some P768L23180S0O0.box := by decide +kernel
theorem sourceP768L23180S1O0 : source (768,23180,1,0) = some P768L23180S1O0.box := by decide +kernel
theorem sourceP768L23180S2O0 : source (768,23180,2,0) = some P768L23180S2O0.box := by decide +kernel
theorem sourceP768L23180S3O0 : source (768,23180,3,0) = some P768L23180S3O0.box := by decide +kernel
theorem sourceP768L23180S5O0 : source (768,23180,5,0) = some P768L23180S5O0.box := by decide +kernel
theorem sourceP768L23180S6O0 : source (768,23180,6,0) = some P768L23180S6O0.box := by decide +kernel
theorem sourceP768L23180S7O0 : source (768,23180,7,0) = some P768L23180S7O0.box := by decide +kernel
theorem sourceP768L23180S9O0 : source (768,23180,9,0) = some P768L23180S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,23159,26,0) ∨ k = (768,23159,27,0) ∨ k = (768,23167,0,0) ∨ k = (768,23167,1,0) ∨ k = (768,23167,2,0) ∨ k = (768,23167,3,0) ∨ k = (768,23167,4,0) ∨ k = (768,23167,6,0) ∨ k = (768,23180,0,0) ∨ k = (768,23180,1,0) ∨ k = (768,23180,2,0) ∨ k = (768,23180,3,0) ∨ k = (768,23180,5,0) ∨ k = (768,23180,6,0) ∨ k = (768,23180,7,0) ∨ k = (768,23180,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L23159S26O0.box = b := Option.some.inj (sourceP768L23159S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0039.rowP768L23159S26O0 p w inside
  · subst k
    have same : P768L23159S27O0.box = b := Option.some.inj (sourceP768L23159S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0039.rowP768L23159S27O0 p w inside
  · subst k
    have same : P768L23167S0O0.box = b := Option.some.inj (sourceP768L23167S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0039.rowP768L23167S0O0 p w inside
  · subst k
    have same : P768L23167S1O0.box = b := Option.some.inj (sourceP768L23167S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0039.rowP768L23167S1O0 p w inside
  · subst k
    have same : P768L23167S2O0.box = b := Option.some.inj (sourceP768L23167S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0039.rowP768L23167S2O0 p w inside
  · subst k
    have same : P768L23167S3O0.box = b := Option.some.inj (sourceP768L23167S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0039.rowP768L23167S3O0 p w inside
  · subst k
    have same : P768L23167S4O0.box = b := Option.some.inj (sourceP768L23167S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0039.rowP768L23167S4O0 p w inside
  · subst k
    have same : P768L23167S6O0.box = b := Option.some.inj (sourceP768L23167S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0039.rowP768L23167S6O0 p w inside
  · subst k
    have same : P768L23180S0O0.box = b := Option.some.inj (sourceP768L23180S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0039.rowP768L23180S0O0 p w inside
  · subst k
    have same : P768L23180S1O0.box = b := Option.some.inj (sourceP768L23180S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0039.rowP768L23180S1O0 p w inside
  · subst k
    have same : P768L23180S2O0.box = b := Option.some.inj (sourceP768L23180S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0039.rowP768L23180S2O0 p w inside
  · subst k
    have same : P768L23180S3O0.box = b := Option.some.inj (sourceP768L23180S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0039.rowP768L23180S3O0 p w inside
  · subst k
    have same : P768L23180S5O0.box = b := Option.some.inj (sourceP768L23180S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0039.rowP768L23180S5O0 p w inside
  · subst k
    have same : P768L23180S6O0.box = b := Option.some.inj (sourceP768L23180S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0039.rowP768L23180S6O0 p w inside
  · subst k
    have same : P768L23180S7O0.box = b := Option.some.inj (sourceP768L23180S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0039.rowP768L23180S7O0 p w inside
  · subst k
    have same : P768L23180S9O0.box = b := Option.some.inj (sourceP768L23180S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0039.rowP768L23180S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0039
