import Cloud.Route.Crop.AppliedLinksPart0768Block0011
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,9686,0,0),P768L9686S0O0.box),((768,9879,0,0),P768L9879S0O0.box),((768,9879,1,0),P768L9879S1O0.box),((768,9879,2,0),P768L9879S2O0.box),((768,10243,1,0),P768L10243S1O0.box),((768,10243,2,0),P768L10243S2O0.box),((768,10243,3,0),P768L10243S3O0.box),((768,10243,4,0),P768L10243S4O0.box),((768,10518,2,0),P768L10518S2O0.box),((768,10518,4,0),P768L10518S4O0.box),((768,10518,5,0),P768L10518S5O0.box),((768,10518,6,0),P768L10518S6O0.box),((768,10539,0,0),P768L10539S0O0.box),((768,10541,0,0),P768L10541S0O0.box),((768,10541,1,0),P768L10541S1O0.box),((768,10541,2,0),P768L10541S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L9686S0O0 : source (768,9686,0,0) = some P768L9686S0O0.box := by decide +kernel
theorem sourceP768L9879S0O0 : source (768,9879,0,0) = some P768L9879S0O0.box := by decide +kernel
theorem sourceP768L9879S1O0 : source (768,9879,1,0) = some P768L9879S1O0.box := by decide +kernel
theorem sourceP768L9879S2O0 : source (768,9879,2,0) = some P768L9879S2O0.box := by decide +kernel
theorem sourceP768L10243S1O0 : source (768,10243,1,0) = some P768L10243S1O0.box := by decide +kernel
theorem sourceP768L10243S2O0 : source (768,10243,2,0) = some P768L10243S2O0.box := by decide +kernel
theorem sourceP768L10243S3O0 : source (768,10243,3,0) = some P768L10243S3O0.box := by decide +kernel
theorem sourceP768L10243S4O0 : source (768,10243,4,0) = some P768L10243S4O0.box := by decide +kernel
theorem sourceP768L10518S2O0 : source (768,10518,2,0) = some P768L10518S2O0.box := by decide +kernel
theorem sourceP768L10518S4O0 : source (768,10518,4,0) = some P768L10518S4O0.box := by decide +kernel
theorem sourceP768L10518S5O0 : source (768,10518,5,0) = some P768L10518S5O0.box := by decide +kernel
theorem sourceP768L10518S6O0 : source (768,10518,6,0) = some P768L10518S6O0.box := by decide +kernel
theorem sourceP768L10539S0O0 : source (768,10539,0,0) = some P768L10539S0O0.box := by decide +kernel
theorem sourceP768L10541S0O0 : source (768,10541,0,0) = some P768L10541S0O0.box := by decide +kernel
theorem sourceP768L10541S1O0 : source (768,10541,1,0) = some P768L10541S1O0.box := by decide +kernel
theorem sourceP768L10541S2O0 : source (768,10541,2,0) = some P768L10541S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,9686,0,0) ∨ k = (768,9879,0,0) ∨ k = (768,9879,1,0) ∨ k = (768,9879,2,0) ∨ k = (768,10243,1,0) ∨ k = (768,10243,2,0) ∨ k = (768,10243,3,0) ∨ k = (768,10243,4,0) ∨ k = (768,10518,2,0) ∨ k = (768,10518,4,0) ∨ k = (768,10518,5,0) ∨ k = (768,10518,6,0) ∨ k = (768,10539,0,0) ∨ k = (768,10541,0,0) ∨ k = (768,10541,1,0) ∨ k = (768,10541,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L9686S0O0.box = b := Option.some.inj (sourceP768L9686S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0011.rowP768L9686S0O0 p w inside
  · subst k
    have same : P768L9879S0O0.box = b := Option.some.inj (sourceP768L9879S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0011.rowP768L9879S0O0 p w inside
  · subst k
    have same : P768L9879S1O0.box = b := Option.some.inj (sourceP768L9879S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0011.rowP768L9879S1O0 p w inside
  · subst k
    have same : P768L9879S2O0.box = b := Option.some.inj (sourceP768L9879S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0011.rowP768L9879S2O0 p w inside
  · subst k
    have same : P768L10243S1O0.box = b := Option.some.inj (sourceP768L10243S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0011.rowP768L10243S1O0 p w inside
  · subst k
    have same : P768L10243S2O0.box = b := Option.some.inj (sourceP768L10243S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0011.rowP768L10243S2O0 p w inside
  · subst k
    have same : P768L10243S3O0.box = b := Option.some.inj (sourceP768L10243S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0011.rowP768L10243S3O0 p w inside
  · subst k
    have same : P768L10243S4O0.box = b := Option.some.inj (sourceP768L10243S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0011.rowP768L10243S4O0 p w inside
  · subst k
    have same : P768L10518S2O0.box = b := Option.some.inj (sourceP768L10518S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0011.rowP768L10518S2O0 p w inside
  · subst k
    have same : P768L10518S4O0.box = b := Option.some.inj (sourceP768L10518S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0011.rowP768L10518S4O0 p w inside
  · subst k
    have same : P768L10518S5O0.box = b := Option.some.inj (sourceP768L10518S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0011.rowP768L10518S5O0 p w inside
  · subst k
    have same : P768L10518S6O0.box = b := Option.some.inj (sourceP768L10518S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0011.rowP768L10518S6O0 p w inside
  · subst k
    have same : P768L10539S0O0.box = b := Option.some.inj (sourceP768L10539S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0011.rowP768L10539S0O0 p w inside
  · subst k
    have same : P768L10541S0O0.box = b := Option.some.inj (sourceP768L10541S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0011.rowP768L10541S0O0 p w inside
  · subst k
    have same : P768L10541S1O0.box = b := Option.some.inj (sourceP768L10541S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0011.rowP768L10541S1O0 p w inside
  · subst k
    have same : P768L10541S2O0.box = b := Option.some.inj (sourceP768L10541S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0011.rowP768L10541S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0011
