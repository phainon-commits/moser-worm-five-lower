import Cloud.Route.Crop.AppliedLinksPart0768Block0027
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0027
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,15279,5,0),P768L15279S5O0.box),((768,15279,6,0),P768L15279S6O0.box),((768,15279,7,0),P768L15279S7O0.box),((768,15279,8,0),P768L15279S8O0.box),((768,15279,9,0),P768L15279S9O0.box),((768,15279,10,0),P768L15279S10O0.box),((768,15290,0,0),P768L15290S0O0.box),((768,15319,0,0),P768L15319S0O0.box),((768,15319,1,0),P768L15319S1O0.box),((768,15328,0,0),P768L15328S0O0.box),((768,16176,0,0),P768L16176S0O0.box),((768,16354,0,0),P768L16354S0O0.box),((768,16354,1,0),P768L16354S1O0.box),((768,16354,2,0),P768L16354S2O0.box),((768,16354,3,0),P768L16354S3O0.box),((768,16727,9,0),P768L16727S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L15279S5O0 : source (768,15279,5,0) = some P768L15279S5O0.box := by decide +kernel
theorem sourceP768L15279S6O0 : source (768,15279,6,0) = some P768L15279S6O0.box := by decide +kernel
theorem sourceP768L15279S7O0 : source (768,15279,7,0) = some P768L15279S7O0.box := by decide +kernel
theorem sourceP768L15279S8O0 : source (768,15279,8,0) = some P768L15279S8O0.box := by decide +kernel
theorem sourceP768L15279S9O0 : source (768,15279,9,0) = some P768L15279S9O0.box := by decide +kernel
theorem sourceP768L15279S10O0 : source (768,15279,10,0) = some P768L15279S10O0.box := by decide +kernel
theorem sourceP768L15290S0O0 : source (768,15290,0,0) = some P768L15290S0O0.box := by decide +kernel
theorem sourceP768L15319S0O0 : source (768,15319,0,0) = some P768L15319S0O0.box := by decide +kernel
theorem sourceP768L15319S1O0 : source (768,15319,1,0) = some P768L15319S1O0.box := by decide +kernel
theorem sourceP768L15328S0O0 : source (768,15328,0,0) = some P768L15328S0O0.box := by decide +kernel
theorem sourceP768L16176S0O0 : source (768,16176,0,0) = some P768L16176S0O0.box := by decide +kernel
theorem sourceP768L16354S0O0 : source (768,16354,0,0) = some P768L16354S0O0.box := by decide +kernel
theorem sourceP768L16354S1O0 : source (768,16354,1,0) = some P768L16354S1O0.box := by decide +kernel
theorem sourceP768L16354S2O0 : source (768,16354,2,0) = some P768L16354S2O0.box := by decide +kernel
theorem sourceP768L16354S3O0 : source (768,16354,3,0) = some P768L16354S3O0.box := by decide +kernel
theorem sourceP768L16727S9O0 : source (768,16727,9,0) = some P768L16727S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,15279,5,0) ∨ k = (768,15279,6,0) ∨ k = (768,15279,7,0) ∨ k = (768,15279,8,0) ∨ k = (768,15279,9,0) ∨ k = (768,15279,10,0) ∨ k = (768,15290,0,0) ∨ k = (768,15319,0,0) ∨ k = (768,15319,1,0) ∨ k = (768,15328,0,0) ∨ k = (768,16176,0,0) ∨ k = (768,16354,0,0) ∨ k = (768,16354,1,0) ∨ k = (768,16354,2,0) ∨ k = (768,16354,3,0) ∨ k = (768,16727,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L15279S5O0.box = b := Option.some.inj (sourceP768L15279S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0027.rowP768L15279S5O0 p w inside
  · subst k
    have same : P768L15279S6O0.box = b := Option.some.inj (sourceP768L15279S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0027.rowP768L15279S6O0 p w inside
  · subst k
    have same : P768L15279S7O0.box = b := Option.some.inj (sourceP768L15279S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0027.rowP768L15279S7O0 p w inside
  · subst k
    have same : P768L15279S8O0.box = b := Option.some.inj (sourceP768L15279S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0027.rowP768L15279S8O0 p w inside
  · subst k
    have same : P768L15279S9O0.box = b := Option.some.inj (sourceP768L15279S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0027.rowP768L15279S9O0 p w inside
  · subst k
    have same : P768L15279S10O0.box = b := Option.some.inj (sourceP768L15279S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0027.rowP768L15279S10O0 p w inside
  · subst k
    have same : P768L15290S0O0.box = b := Option.some.inj (sourceP768L15290S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0027.rowP768L15290S0O0 p w inside
  · subst k
    have same : P768L15319S0O0.box = b := Option.some.inj (sourceP768L15319S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0027.rowP768L15319S0O0 p w inside
  · subst k
    have same : P768L15319S1O0.box = b := Option.some.inj (sourceP768L15319S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0027.rowP768L15319S1O0 p w inside
  · subst k
    have same : P768L15328S0O0.box = b := Option.some.inj (sourceP768L15328S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0027.rowP768L15328S0O0 p w inside
  · subst k
    have same : P768L16176S0O0.box = b := Option.some.inj (sourceP768L16176S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0027.rowP768L16176S0O0 p w inside
  · subst k
    have same : P768L16354S0O0.box = b := Option.some.inj (sourceP768L16354S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0027.rowP768L16354S0O0 p w inside
  · subst k
    have same : P768L16354S1O0.box = b := Option.some.inj (sourceP768L16354S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0027.rowP768L16354S1O0 p w inside
  · subst k
    have same : P768L16354S2O0.box = b := Option.some.inj (sourceP768L16354S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0027.rowP768L16354S2O0 p w inside
  · subst k
    have same : P768L16354S3O0.box = b := Option.some.inj (sourceP768L16354S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0027.rowP768L16354S3O0 p w inside
  · subst k
    have same : P768L16727S9O0.box = b := Option.some.inj (sourceP768L16727S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0027.rowP768L16727S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0027
