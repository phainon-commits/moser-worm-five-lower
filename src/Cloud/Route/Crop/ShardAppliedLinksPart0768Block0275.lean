import Cloud.Route.Crop.AppliedLinksPart0768Block0275
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0275
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,34889,26,0),P768L34889S26O0.box),((768,34889,29,0),P768L34889S29O0.box),((768,34889,30,0),P768L34889S30O0.box),((768,34893,0,0),P768L34893S0O0.box),((768,34893,5,0),P768L34893S5O0.box),((768,34893,8,0),P768L34893S8O0.box),((768,34893,9,0),P768L34893S9O0.box),((768,34893,14,0),P768L34893S14O0.box),((768,34893,17,0),P768L34893S17O0.box),((768,34893,18,0),P768L34893S18O0.box),((768,34893,22,0),P768L34893S22O0.box),((768,34895,0,0),P768L34895S0O0.box),((768,34895,12,0),P768L34895S12O0.box),((768,34895,17,0),P768L34895S17O0.box),((768,34899,0,0),P768L34899S0O0.box),((768,34899,1,0),P768L34899S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L34889S26O0 : source (768,34889,26,0) = some P768L34889S26O0.box := by decide +kernel
theorem sourceP768L34889S29O0 : source (768,34889,29,0) = some P768L34889S29O0.box := by decide +kernel
theorem sourceP768L34889S30O0 : source (768,34889,30,0) = some P768L34889S30O0.box := by decide +kernel
theorem sourceP768L34893S0O0 : source (768,34893,0,0) = some P768L34893S0O0.box := by decide +kernel
theorem sourceP768L34893S5O0 : source (768,34893,5,0) = some P768L34893S5O0.box := by decide +kernel
theorem sourceP768L34893S8O0 : source (768,34893,8,0) = some P768L34893S8O0.box := by decide +kernel
theorem sourceP768L34893S9O0 : source (768,34893,9,0) = some P768L34893S9O0.box := by decide +kernel
theorem sourceP768L34893S14O0 : source (768,34893,14,0) = some P768L34893S14O0.box := by decide +kernel
theorem sourceP768L34893S17O0 : source (768,34893,17,0) = some P768L34893S17O0.box := by decide +kernel
theorem sourceP768L34893S18O0 : source (768,34893,18,0) = some P768L34893S18O0.box := by decide +kernel
theorem sourceP768L34893S22O0 : source (768,34893,22,0) = some P768L34893S22O0.box := by decide +kernel
theorem sourceP768L34895S0O0 : source (768,34895,0,0) = some P768L34895S0O0.box := by decide +kernel
theorem sourceP768L34895S12O0 : source (768,34895,12,0) = some P768L34895S12O0.box := by decide +kernel
theorem sourceP768L34895S17O0 : source (768,34895,17,0) = some P768L34895S17O0.box := by decide +kernel
theorem sourceP768L34899S0O0 : source (768,34899,0,0) = some P768L34899S0O0.box := by decide +kernel
theorem sourceP768L34899S1O0 : source (768,34899,1,0) = some P768L34899S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,34889,26,0) ∨ k = (768,34889,29,0) ∨ k = (768,34889,30,0) ∨ k = (768,34893,0,0) ∨ k = (768,34893,5,0) ∨ k = (768,34893,8,0) ∨ k = (768,34893,9,0) ∨ k = (768,34893,14,0) ∨ k = (768,34893,17,0) ∨ k = (768,34893,18,0) ∨ k = (768,34893,22,0) ∨ k = (768,34895,0,0) ∨ k = (768,34895,12,0) ∨ k = (768,34895,17,0) ∨ k = (768,34899,0,0) ∨ k = (768,34899,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L34889S26O0.box = b := Option.some.inj (sourceP768L34889S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0275.rowP768L34889S26O0 p w inside
  · subst k
    have same : P768L34889S29O0.box = b := Option.some.inj (sourceP768L34889S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0275.rowP768L34889S29O0 p w inside
  · subst k
    have same : P768L34889S30O0.box = b := Option.some.inj (sourceP768L34889S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0275.rowP768L34889S30O0 p w inside
  · subst k
    have same : P768L34893S0O0.box = b := Option.some.inj (sourceP768L34893S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0275.rowP768L34893S0O0 p w inside
  · subst k
    have same : P768L34893S5O0.box = b := Option.some.inj (sourceP768L34893S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0275.rowP768L34893S5O0 p w inside
  · subst k
    have same : P768L34893S8O0.box = b := Option.some.inj (sourceP768L34893S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0275.rowP768L34893S8O0 p w inside
  · subst k
    have same : P768L34893S9O0.box = b := Option.some.inj (sourceP768L34893S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0275.rowP768L34893S9O0 p w inside
  · subst k
    have same : P768L34893S14O0.box = b := Option.some.inj (sourceP768L34893S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0275.rowP768L34893S14O0 p w inside
  · subst k
    have same : P768L34893S17O0.box = b := Option.some.inj (sourceP768L34893S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0275.rowP768L34893S17O0 p w inside
  · subst k
    have same : P768L34893S18O0.box = b := Option.some.inj (sourceP768L34893S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0275.rowP768L34893S18O0 p w inside
  · subst k
    have same : P768L34893S22O0.box = b := Option.some.inj (sourceP768L34893S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0275.rowP768L34893S22O0 p w inside
  · subst k
    have same : P768L34895S0O0.box = b := Option.some.inj (sourceP768L34895S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0275.rowP768L34895S0O0 p w inside
  · subst k
    have same : P768L34895S12O0.box = b := Option.some.inj (sourceP768L34895S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0275.rowP768L34895S12O0 p w inside
  · subst k
    have same : P768L34895S17O0.box = b := Option.some.inj (sourceP768L34895S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0275.rowP768L34895S17O0 p w inside
  · subst k
    have same : P768L34899S0O0.box = b := Option.some.inj (sourceP768L34899S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0275.rowP768L34899S0O0 p w inside
  · subst k
    have same : P768L34899S1O0.box = b := Option.some.inj (sourceP768L34899S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0275.rowP768L34899S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0275
