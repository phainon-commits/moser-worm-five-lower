import Cloud.Route.Crop.AppliedLinksPart0768Block0052
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0052
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,23508,2,0),P768L23508S2O0.box),((768,23508,10,0),P768L23508S10O0.box),((768,23563,0,0),P768L23563S0O0.box),((768,23563,1,0),P768L23563S1O0.box),((768,23563,2,0),P768L23563S2O0.box),((768,23563,3,0),P768L23563S3O0.box),((768,23563,4,0),P768L23563S4O0.box),((768,23563,5,0),P768L23563S5O0.box),((768,23563,6,0),P768L23563S6O0.box),((768,23563,7,0),P768L23563S7O0.box),((768,23563,8,0),P768L23563S8O0.box),((768,23563,9,0),P768L23563S9O0.box),((768,23563,10,0),P768L23563S10O0.box),((768,23568,0,0),P768L23568S0O0.box),((768,23568,1,0),P768L23568S1O0.box),((768,23568,2,0),P768L23568S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L23508S2O0 : source (768,23508,2,0) = some P768L23508S2O0.box := by decide +kernel
theorem sourceP768L23508S10O0 : source (768,23508,10,0) = some P768L23508S10O0.box := by decide +kernel
theorem sourceP768L23563S0O0 : source (768,23563,0,0) = some P768L23563S0O0.box := by decide +kernel
theorem sourceP768L23563S1O0 : source (768,23563,1,0) = some P768L23563S1O0.box := by decide +kernel
theorem sourceP768L23563S2O0 : source (768,23563,2,0) = some P768L23563S2O0.box := by decide +kernel
theorem sourceP768L23563S3O0 : source (768,23563,3,0) = some P768L23563S3O0.box := by decide +kernel
theorem sourceP768L23563S4O0 : source (768,23563,4,0) = some P768L23563S4O0.box := by decide +kernel
theorem sourceP768L23563S5O0 : source (768,23563,5,0) = some P768L23563S5O0.box := by decide +kernel
theorem sourceP768L23563S6O0 : source (768,23563,6,0) = some P768L23563S6O0.box := by decide +kernel
theorem sourceP768L23563S7O0 : source (768,23563,7,0) = some P768L23563S7O0.box := by decide +kernel
theorem sourceP768L23563S8O0 : source (768,23563,8,0) = some P768L23563S8O0.box := by decide +kernel
theorem sourceP768L23563S9O0 : source (768,23563,9,0) = some P768L23563S9O0.box := by decide +kernel
theorem sourceP768L23563S10O0 : source (768,23563,10,0) = some P768L23563S10O0.box := by decide +kernel
theorem sourceP768L23568S0O0 : source (768,23568,0,0) = some P768L23568S0O0.box := by decide +kernel
theorem sourceP768L23568S1O0 : source (768,23568,1,0) = some P768L23568S1O0.box := by decide +kernel
theorem sourceP768L23568S2O0 : source (768,23568,2,0) = some P768L23568S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,23508,2,0) ∨ k = (768,23508,10,0) ∨ k = (768,23563,0,0) ∨ k = (768,23563,1,0) ∨ k = (768,23563,2,0) ∨ k = (768,23563,3,0) ∨ k = (768,23563,4,0) ∨ k = (768,23563,5,0) ∨ k = (768,23563,6,0) ∨ k = (768,23563,7,0) ∨ k = (768,23563,8,0) ∨ k = (768,23563,9,0) ∨ k = (768,23563,10,0) ∨ k = (768,23568,0,0) ∨ k = (768,23568,1,0) ∨ k = (768,23568,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L23508S2O0.box = b := Option.some.inj (sourceP768L23508S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0052.rowP768L23508S2O0 p w inside
  · subst k
    have same : P768L23508S10O0.box = b := Option.some.inj (sourceP768L23508S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0052.rowP768L23508S10O0 p w inside
  · subst k
    have same : P768L23563S0O0.box = b := Option.some.inj (sourceP768L23563S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0052.rowP768L23563S0O0 p w inside
  · subst k
    have same : P768L23563S1O0.box = b := Option.some.inj (sourceP768L23563S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0052.rowP768L23563S1O0 p w inside
  · subst k
    have same : P768L23563S2O0.box = b := Option.some.inj (sourceP768L23563S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0052.rowP768L23563S2O0 p w inside
  · subst k
    have same : P768L23563S3O0.box = b := Option.some.inj (sourceP768L23563S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0052.rowP768L23563S3O0 p w inside
  · subst k
    have same : P768L23563S4O0.box = b := Option.some.inj (sourceP768L23563S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0052.rowP768L23563S4O0 p w inside
  · subst k
    have same : P768L23563S5O0.box = b := Option.some.inj (sourceP768L23563S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0052.rowP768L23563S5O0 p w inside
  · subst k
    have same : P768L23563S6O0.box = b := Option.some.inj (sourceP768L23563S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0052.rowP768L23563S6O0 p w inside
  · subst k
    have same : P768L23563S7O0.box = b := Option.some.inj (sourceP768L23563S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0052.rowP768L23563S7O0 p w inside
  · subst k
    have same : P768L23563S8O0.box = b := Option.some.inj (sourceP768L23563S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0052.rowP768L23563S8O0 p w inside
  · subst k
    have same : P768L23563S9O0.box = b := Option.some.inj (sourceP768L23563S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0052.rowP768L23563S9O0 p w inside
  · subst k
    have same : P768L23563S10O0.box = b := Option.some.inj (sourceP768L23563S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0052.rowP768L23563S10O0 p w inside
  · subst k
    have same : P768L23568S0O0.box = b := Option.some.inj (sourceP768L23568S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0052.rowP768L23568S0O0 p w inside
  · subst k
    have same : P768L23568S1O0.box = b := Option.some.inj (sourceP768L23568S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0052.rowP768L23568S1O0 p w inside
  · subst k
    have same : P768L23568S2O0.box = b := Option.some.inj (sourceP768L23568S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0052.rowP768L23568S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0052
