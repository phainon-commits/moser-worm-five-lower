import Cloud.Route.Crop.AppliedLinksPart0768Block0263
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0263
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,34815,10,0),P768L34815S10O0.box),((768,34815,12,0),P768L34815S12O0.box),((768,34824,2,0),P768L34824S2O0.box),((768,34824,3,0),P768L34824S3O0.box),((768,34824,9,0),P768L34824S9O0.box),((768,34824,10,0),P768L34824S10O0.box),((768,34827,4,0),P768L34827S4O0.box),((768,34862,0,0),P768L34862S0O0.box),((768,34862,1,0),P768L34862S1O0.box),((768,34862,8,0),P768L34862S8O0.box),((768,34862,11,0),P768L34862S11O0.box),((768,34862,12,0),P768L34862S12O0.box),((768,34862,19,0),P768L34862S19O0.box),((768,34862,21,0),P768L34862S21O0.box),((768,34862,22,0),P768L34862S22O0.box),((768,34862,24,0),P768L34862S24O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L34815S10O0 : source (768,34815,10,0) = some P768L34815S10O0.box := by decide +kernel
theorem sourceP768L34815S12O0 : source (768,34815,12,0) = some P768L34815S12O0.box := by decide +kernel
theorem sourceP768L34824S2O0 : source (768,34824,2,0) = some P768L34824S2O0.box := by decide +kernel
theorem sourceP768L34824S3O0 : source (768,34824,3,0) = some P768L34824S3O0.box := by decide +kernel
theorem sourceP768L34824S9O0 : source (768,34824,9,0) = some P768L34824S9O0.box := by decide +kernel
theorem sourceP768L34824S10O0 : source (768,34824,10,0) = some P768L34824S10O0.box := by decide +kernel
theorem sourceP768L34827S4O0 : source (768,34827,4,0) = some P768L34827S4O0.box := by decide +kernel
theorem sourceP768L34862S0O0 : source (768,34862,0,0) = some P768L34862S0O0.box := by decide +kernel
theorem sourceP768L34862S1O0 : source (768,34862,1,0) = some P768L34862S1O0.box := by decide +kernel
theorem sourceP768L34862S8O0 : source (768,34862,8,0) = some P768L34862S8O0.box := by decide +kernel
theorem sourceP768L34862S11O0 : source (768,34862,11,0) = some P768L34862S11O0.box := by decide +kernel
theorem sourceP768L34862S12O0 : source (768,34862,12,0) = some P768L34862S12O0.box := by decide +kernel
theorem sourceP768L34862S19O0 : source (768,34862,19,0) = some P768L34862S19O0.box := by decide +kernel
theorem sourceP768L34862S21O0 : source (768,34862,21,0) = some P768L34862S21O0.box := by decide +kernel
theorem sourceP768L34862S22O0 : source (768,34862,22,0) = some P768L34862S22O0.box := by decide +kernel
theorem sourceP768L34862S24O0 : source (768,34862,24,0) = some P768L34862S24O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,34815,10,0) ∨ k = (768,34815,12,0) ∨ k = (768,34824,2,0) ∨ k = (768,34824,3,0) ∨ k = (768,34824,9,0) ∨ k = (768,34824,10,0) ∨ k = (768,34827,4,0) ∨ k = (768,34862,0,0) ∨ k = (768,34862,1,0) ∨ k = (768,34862,8,0) ∨ k = (768,34862,11,0) ∨ k = (768,34862,12,0) ∨ k = (768,34862,19,0) ∨ k = (768,34862,21,0) ∨ k = (768,34862,22,0) ∨ k = (768,34862,24,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L34815S10O0.box = b := Option.some.inj (sourceP768L34815S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0263.rowP768L34815S10O0 p w inside
  · subst k
    have same : P768L34815S12O0.box = b := Option.some.inj (sourceP768L34815S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0263.rowP768L34815S12O0 p w inside
  · subst k
    have same : P768L34824S2O0.box = b := Option.some.inj (sourceP768L34824S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0263.rowP768L34824S2O0 p w inside
  · subst k
    have same : P768L34824S3O0.box = b := Option.some.inj (sourceP768L34824S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0263.rowP768L34824S3O0 p w inside
  · subst k
    have same : P768L34824S9O0.box = b := Option.some.inj (sourceP768L34824S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0263.rowP768L34824S9O0 p w inside
  · subst k
    have same : P768L34824S10O0.box = b := Option.some.inj (sourceP768L34824S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0263.rowP768L34824S10O0 p w inside
  · subst k
    have same : P768L34827S4O0.box = b := Option.some.inj (sourceP768L34827S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0263.rowP768L34827S4O0 p w inside
  · subst k
    have same : P768L34862S0O0.box = b := Option.some.inj (sourceP768L34862S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0263.rowP768L34862S0O0 p w inside
  · subst k
    have same : P768L34862S1O0.box = b := Option.some.inj (sourceP768L34862S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0263.rowP768L34862S1O0 p w inside
  · subst k
    have same : P768L34862S8O0.box = b := Option.some.inj (sourceP768L34862S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0263.rowP768L34862S8O0 p w inside
  · subst k
    have same : P768L34862S11O0.box = b := Option.some.inj (sourceP768L34862S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0263.rowP768L34862S11O0 p w inside
  · subst k
    have same : P768L34862S12O0.box = b := Option.some.inj (sourceP768L34862S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0263.rowP768L34862S12O0 p w inside
  · subst k
    have same : P768L34862S19O0.box = b := Option.some.inj (sourceP768L34862S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0263.rowP768L34862S19O0 p w inside
  · subst k
    have same : P768L34862S21O0.box = b := Option.some.inj (sourceP768L34862S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0263.rowP768L34862S21O0 p w inside
  · subst k
    have same : P768L34862S22O0.box = b := Option.some.inj (sourceP768L34862S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0263.rowP768L34862S22O0 p w inside
  · subst k
    have same : P768L34862S24O0.box = b := Option.some.inj (sourceP768L34862S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0263.rowP768L34862S24O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0263
