import Cloud.Route.Crop.AppliedLinksPart0768Block0042
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0042
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,23206,2,0),P768L23206S2O0.box),((768,23206,4,0),P768L23206S4O0.box),((768,23206,7,0),P768L23206S7O0.box),((768,23206,9,0),P768L23206S9O0.box),((768,23206,12,0),P768L23206S12O0.box),((768,23213,0,0),P768L23213S0O0.box),((768,23213,1,0),P768L23213S1O0.box),((768,23213,2,0),P768L23213S2O0.box),((768,23213,3,0),P768L23213S3O0.box),((768,23213,4,0),P768L23213S4O0.box),((768,23213,5,0),P768L23213S5O0.box),((768,23213,7,0),P768L23213S7O0.box),((768,23213,8,0),P768L23213S8O0.box),((768,23213,9,0),P768L23213S9O0.box),((768,23213,14,0),P768L23213S14O0.box),((768,23213,15,0),P768L23213S15O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L23206S2O0 : source (768,23206,2,0) = some P768L23206S2O0.box := by decide +kernel
theorem sourceP768L23206S4O0 : source (768,23206,4,0) = some P768L23206S4O0.box := by decide +kernel
theorem sourceP768L23206S7O0 : source (768,23206,7,0) = some P768L23206S7O0.box := by decide +kernel
theorem sourceP768L23206S9O0 : source (768,23206,9,0) = some P768L23206S9O0.box := by decide +kernel
theorem sourceP768L23206S12O0 : source (768,23206,12,0) = some P768L23206S12O0.box := by decide +kernel
theorem sourceP768L23213S0O0 : source (768,23213,0,0) = some P768L23213S0O0.box := by decide +kernel
theorem sourceP768L23213S1O0 : source (768,23213,1,0) = some P768L23213S1O0.box := by decide +kernel
theorem sourceP768L23213S2O0 : source (768,23213,2,0) = some P768L23213S2O0.box := by decide +kernel
theorem sourceP768L23213S3O0 : source (768,23213,3,0) = some P768L23213S3O0.box := by decide +kernel
theorem sourceP768L23213S4O0 : source (768,23213,4,0) = some P768L23213S4O0.box := by decide +kernel
theorem sourceP768L23213S5O0 : source (768,23213,5,0) = some P768L23213S5O0.box := by decide +kernel
theorem sourceP768L23213S7O0 : source (768,23213,7,0) = some P768L23213S7O0.box := by decide +kernel
theorem sourceP768L23213S8O0 : source (768,23213,8,0) = some P768L23213S8O0.box := by decide +kernel
theorem sourceP768L23213S9O0 : source (768,23213,9,0) = some P768L23213S9O0.box := by decide +kernel
theorem sourceP768L23213S14O0 : source (768,23213,14,0) = some P768L23213S14O0.box := by decide +kernel
theorem sourceP768L23213S15O0 : source (768,23213,15,0) = some P768L23213S15O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,23206,2,0) ∨ k = (768,23206,4,0) ∨ k = (768,23206,7,0) ∨ k = (768,23206,9,0) ∨ k = (768,23206,12,0) ∨ k = (768,23213,0,0) ∨ k = (768,23213,1,0) ∨ k = (768,23213,2,0) ∨ k = (768,23213,3,0) ∨ k = (768,23213,4,0) ∨ k = (768,23213,5,0) ∨ k = (768,23213,7,0) ∨ k = (768,23213,8,0) ∨ k = (768,23213,9,0) ∨ k = (768,23213,14,0) ∨ k = (768,23213,15,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L23206S2O0.box = b := Option.some.inj (sourceP768L23206S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0042.rowP768L23206S2O0 p w inside
  · subst k
    have same : P768L23206S4O0.box = b := Option.some.inj (sourceP768L23206S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0042.rowP768L23206S4O0 p w inside
  · subst k
    have same : P768L23206S7O0.box = b := Option.some.inj (sourceP768L23206S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0042.rowP768L23206S7O0 p w inside
  · subst k
    have same : P768L23206S9O0.box = b := Option.some.inj (sourceP768L23206S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0042.rowP768L23206S9O0 p w inside
  · subst k
    have same : P768L23206S12O0.box = b := Option.some.inj (sourceP768L23206S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0042.rowP768L23206S12O0 p w inside
  · subst k
    have same : P768L23213S0O0.box = b := Option.some.inj (sourceP768L23213S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0042.rowP768L23213S0O0 p w inside
  · subst k
    have same : P768L23213S1O0.box = b := Option.some.inj (sourceP768L23213S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0042.rowP768L23213S1O0 p w inside
  · subst k
    have same : P768L23213S2O0.box = b := Option.some.inj (sourceP768L23213S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0042.rowP768L23213S2O0 p w inside
  · subst k
    have same : P768L23213S3O0.box = b := Option.some.inj (sourceP768L23213S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0042.rowP768L23213S3O0 p w inside
  · subst k
    have same : P768L23213S4O0.box = b := Option.some.inj (sourceP768L23213S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0042.rowP768L23213S4O0 p w inside
  · subst k
    have same : P768L23213S5O0.box = b := Option.some.inj (sourceP768L23213S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0042.rowP768L23213S5O0 p w inside
  · subst k
    have same : P768L23213S7O0.box = b := Option.some.inj (sourceP768L23213S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0042.rowP768L23213S7O0 p w inside
  · subst k
    have same : P768L23213S8O0.box = b := Option.some.inj (sourceP768L23213S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0042.rowP768L23213S8O0 p w inside
  · subst k
    have same : P768L23213S9O0.box = b := Option.some.inj (sourceP768L23213S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0042.rowP768L23213S9O0 p w inside
  · subst k
    have same : P768L23213S14O0.box = b := Option.some.inj (sourceP768L23213S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0042.rowP768L23213S14O0 p w inside
  · subst k
    have same : P768L23213S15O0.box = b := Option.some.inj (sourceP768L23213S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0042.rowP768L23213S15O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0042
