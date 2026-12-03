import Cloud.Route.Crop.AppliedLinksPart0768Block0219
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0219
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,30213,10,0),P768L30213S10O0.box),((768,30217,16,0),P768L30217S16O0.box),((768,30218,9,0),P768L30218S9O0.box),((768,30230,10,0),P768L30230S10O0.box),((768,30232,8,0),P768L30232S8O0.box),((768,30232,11,0),P768L30232S11O0.box),((768,30237,11,0),P768L30237S11O0.box),((768,30237,14,0),P768L30237S14O0.box),((768,30242,6,0),P768L30242S6O0.box),((768,30242,7,0),P768L30242S7O0.box),((768,30242,8,0),P768L30242S8O0.box),((768,30242,9,0),P768L30242S9O0.box),((768,30243,1,0),P768L30243S1O0.box),((768,30243,2,0),P768L30243S2O0.box),((768,30243,3,0),P768L30243S3O0.box),((768,30243,4,0),P768L30243S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L30213S10O0 : source (768,30213,10,0) = some P768L30213S10O0.box := by decide +kernel
theorem sourceP768L30217S16O0 : source (768,30217,16,0) = some P768L30217S16O0.box := by decide +kernel
theorem sourceP768L30218S9O0 : source (768,30218,9,0) = some P768L30218S9O0.box := by decide +kernel
theorem sourceP768L30230S10O0 : source (768,30230,10,0) = some P768L30230S10O0.box := by decide +kernel
theorem sourceP768L30232S8O0 : source (768,30232,8,0) = some P768L30232S8O0.box := by decide +kernel
theorem sourceP768L30232S11O0 : source (768,30232,11,0) = some P768L30232S11O0.box := by decide +kernel
theorem sourceP768L30237S11O0 : source (768,30237,11,0) = some P768L30237S11O0.box := by decide +kernel
theorem sourceP768L30237S14O0 : source (768,30237,14,0) = some P768L30237S14O0.box := by decide +kernel
theorem sourceP768L30242S6O0 : source (768,30242,6,0) = some P768L30242S6O0.box := by decide +kernel
theorem sourceP768L30242S7O0 : source (768,30242,7,0) = some P768L30242S7O0.box := by decide +kernel
theorem sourceP768L30242S8O0 : source (768,30242,8,0) = some P768L30242S8O0.box := by decide +kernel
theorem sourceP768L30242S9O0 : source (768,30242,9,0) = some P768L30242S9O0.box := by decide +kernel
theorem sourceP768L30243S1O0 : source (768,30243,1,0) = some P768L30243S1O0.box := by decide +kernel
theorem sourceP768L30243S2O0 : source (768,30243,2,0) = some P768L30243S2O0.box := by decide +kernel
theorem sourceP768L30243S3O0 : source (768,30243,3,0) = some P768L30243S3O0.box := by decide +kernel
theorem sourceP768L30243S4O0 : source (768,30243,4,0) = some P768L30243S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,30213,10,0) ∨ k = (768,30217,16,0) ∨ k = (768,30218,9,0) ∨ k = (768,30230,10,0) ∨ k = (768,30232,8,0) ∨ k = (768,30232,11,0) ∨ k = (768,30237,11,0) ∨ k = (768,30237,14,0) ∨ k = (768,30242,6,0) ∨ k = (768,30242,7,0) ∨ k = (768,30242,8,0) ∨ k = (768,30242,9,0) ∨ k = (768,30243,1,0) ∨ k = (768,30243,2,0) ∨ k = (768,30243,3,0) ∨ k = (768,30243,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L30213S10O0.box = b := Option.some.inj (sourceP768L30213S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0219.rowP768L30213S10O0 p w inside
  · subst k
    have same : P768L30217S16O0.box = b := Option.some.inj (sourceP768L30217S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0219.rowP768L30217S16O0 p w inside
  · subst k
    have same : P768L30218S9O0.box = b := Option.some.inj (sourceP768L30218S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0219.rowP768L30218S9O0 p w inside
  · subst k
    have same : P768L30230S10O0.box = b := Option.some.inj (sourceP768L30230S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0219.rowP768L30230S10O0 p w inside
  · subst k
    have same : P768L30232S8O0.box = b := Option.some.inj (sourceP768L30232S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0219.rowP768L30232S8O0 p w inside
  · subst k
    have same : P768L30232S11O0.box = b := Option.some.inj (sourceP768L30232S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0219.rowP768L30232S11O0 p w inside
  · subst k
    have same : P768L30237S11O0.box = b := Option.some.inj (sourceP768L30237S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0219.rowP768L30237S11O0 p w inside
  · subst k
    have same : P768L30237S14O0.box = b := Option.some.inj (sourceP768L30237S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0219.rowP768L30237S14O0 p w inside
  · subst k
    have same : P768L30242S6O0.box = b := Option.some.inj (sourceP768L30242S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0219.rowP768L30242S6O0 p w inside
  · subst k
    have same : P768L30242S7O0.box = b := Option.some.inj (sourceP768L30242S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0219.rowP768L30242S7O0 p w inside
  · subst k
    have same : P768L30242S8O0.box = b := Option.some.inj (sourceP768L30242S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0219.rowP768L30242S8O0 p w inside
  · subst k
    have same : P768L30242S9O0.box = b := Option.some.inj (sourceP768L30242S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0219.rowP768L30242S9O0 p w inside
  · subst k
    have same : P768L30243S1O0.box = b := Option.some.inj (sourceP768L30243S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0219.rowP768L30243S1O0 p w inside
  · subst k
    have same : P768L30243S2O0.box = b := Option.some.inj (sourceP768L30243S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0219.rowP768L30243S2O0 p w inside
  · subst k
    have same : P768L30243S3O0.box = b := Option.some.inj (sourceP768L30243S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0219.rowP768L30243S3O0 p w inside
  · subst k
    have same : P768L30243S4O0.box = b := Option.some.inj (sourceP768L30243S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0219.rowP768L30243S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0219
