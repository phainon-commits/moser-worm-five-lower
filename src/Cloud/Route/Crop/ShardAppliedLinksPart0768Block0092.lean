import Cloud.Route.Crop.AppliedLinksPart0768Block0092
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0092
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27339,2,0),P768L27339S2O0.box),((768,27339,3,0),P768L27339S3O0.box),((768,27339,4,0),P768L27339S4O0.box),((768,27339,5,0),P768L27339S5O0.box),((768,27339,6,0),P768L27339S6O0.box),((768,27354,0,0),P768L27354S0O0.box),((768,27354,1,0),P768L27354S1O0.box),((768,27354,2,0),P768L27354S2O0.box),((768,27354,3,0),P768L27354S3O0.box),((768,27354,4,0),P768L27354S4O0.box),((768,27354,5,0),P768L27354S5O0.box),((768,27354,6,0),P768L27354S6O0.box),((768,27354,7,0),P768L27354S7O0.box),((768,27356,0,0),P768L27356S0O0.box),((768,27356,1,0),P768L27356S1O0.box),((768,27356,2,0),P768L27356S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27339S2O0 : source (768,27339,2,0) = some P768L27339S2O0.box := by decide +kernel
theorem sourceP768L27339S3O0 : source (768,27339,3,0) = some P768L27339S3O0.box := by decide +kernel
theorem sourceP768L27339S4O0 : source (768,27339,4,0) = some P768L27339S4O0.box := by decide +kernel
theorem sourceP768L27339S5O0 : source (768,27339,5,0) = some P768L27339S5O0.box := by decide +kernel
theorem sourceP768L27339S6O0 : source (768,27339,6,0) = some P768L27339S6O0.box := by decide +kernel
theorem sourceP768L27354S0O0 : source (768,27354,0,0) = some P768L27354S0O0.box := by decide +kernel
theorem sourceP768L27354S1O0 : source (768,27354,1,0) = some P768L27354S1O0.box := by decide +kernel
theorem sourceP768L27354S2O0 : source (768,27354,2,0) = some P768L27354S2O0.box := by decide +kernel
theorem sourceP768L27354S3O0 : source (768,27354,3,0) = some P768L27354S3O0.box := by decide +kernel
theorem sourceP768L27354S4O0 : source (768,27354,4,0) = some P768L27354S4O0.box := by decide +kernel
theorem sourceP768L27354S5O0 : source (768,27354,5,0) = some P768L27354S5O0.box := by decide +kernel
theorem sourceP768L27354S6O0 : source (768,27354,6,0) = some P768L27354S6O0.box := by decide +kernel
theorem sourceP768L27354S7O0 : source (768,27354,7,0) = some P768L27354S7O0.box := by decide +kernel
theorem sourceP768L27356S0O0 : source (768,27356,0,0) = some P768L27356S0O0.box := by decide +kernel
theorem sourceP768L27356S1O0 : source (768,27356,1,0) = some P768L27356S1O0.box := by decide +kernel
theorem sourceP768L27356S2O0 : source (768,27356,2,0) = some P768L27356S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27339,2,0) ∨ k = (768,27339,3,0) ∨ k = (768,27339,4,0) ∨ k = (768,27339,5,0) ∨ k = (768,27339,6,0) ∨ k = (768,27354,0,0) ∨ k = (768,27354,1,0) ∨ k = (768,27354,2,0) ∨ k = (768,27354,3,0) ∨ k = (768,27354,4,0) ∨ k = (768,27354,5,0) ∨ k = (768,27354,6,0) ∨ k = (768,27354,7,0) ∨ k = (768,27356,0,0) ∨ k = (768,27356,1,0) ∨ k = (768,27356,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27339S2O0.box = b := Option.some.inj (sourceP768L27339S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0092.rowP768L27339S2O0 p w inside
  · subst k
    have same : P768L27339S3O0.box = b := Option.some.inj (sourceP768L27339S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0092.rowP768L27339S3O0 p w inside
  · subst k
    have same : P768L27339S4O0.box = b := Option.some.inj (sourceP768L27339S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0092.rowP768L27339S4O0 p w inside
  · subst k
    have same : P768L27339S5O0.box = b := Option.some.inj (sourceP768L27339S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0092.rowP768L27339S5O0 p w inside
  · subst k
    have same : P768L27339S6O0.box = b := Option.some.inj (sourceP768L27339S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0092.rowP768L27339S6O0 p w inside
  · subst k
    have same : P768L27354S0O0.box = b := Option.some.inj (sourceP768L27354S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0092.rowP768L27354S0O0 p w inside
  · subst k
    have same : P768L27354S1O0.box = b := Option.some.inj (sourceP768L27354S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0092.rowP768L27354S1O0 p w inside
  · subst k
    have same : P768L27354S2O0.box = b := Option.some.inj (sourceP768L27354S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0092.rowP768L27354S2O0 p w inside
  · subst k
    have same : P768L27354S3O0.box = b := Option.some.inj (sourceP768L27354S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0092.rowP768L27354S3O0 p w inside
  · subst k
    have same : P768L27354S4O0.box = b := Option.some.inj (sourceP768L27354S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0092.rowP768L27354S4O0 p w inside
  · subst k
    have same : P768L27354S5O0.box = b := Option.some.inj (sourceP768L27354S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0092.rowP768L27354S5O0 p w inside
  · subst k
    have same : P768L27354S6O0.box = b := Option.some.inj (sourceP768L27354S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0092.rowP768L27354S6O0 p w inside
  · subst k
    have same : P768L27354S7O0.box = b := Option.some.inj (sourceP768L27354S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0092.rowP768L27354S7O0 p w inside
  · subst k
    have same : P768L27356S0O0.box = b := Option.some.inj (sourceP768L27356S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0092.rowP768L27356S0O0 p w inside
  · subst k
    have same : P768L27356S1O0.box = b := Option.some.inj (sourceP768L27356S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0092.rowP768L27356S1O0 p w inside
  · subst k
    have same : P768L27356S2O0.box = b := Option.some.inj (sourceP768L27356S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0092.rowP768L27356S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0092
