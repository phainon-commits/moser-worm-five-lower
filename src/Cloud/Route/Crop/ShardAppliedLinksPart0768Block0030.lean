import Cloud.Route.Crop.AppliedLinksPart0768Block0030
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0030
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,18131,3,0),P768L18131S3O0.box),((768,18131,4,0),P768L18131S4O0.box),((768,18131,5,0),P768L18131S5O0.box),((768,18131,7,0),P768L18131S7O0.box),((768,18131,8,0),P768L18131S8O0.box),((768,18152,0,0),P768L18152S0O0.box),((768,18152,1,0),P768L18152S1O0.box),((768,18152,2,0),P768L18152S2O0.box),((768,18152,3,0),P768L18152S3O0.box),((768,18424,0,0),P768L18424S0O0.box),((768,18450,0,0),P768L18450S0O0.box),((768,18652,2,0),P768L18652S2O0.box),((768,18652,4,0),P768L18652S4O0.box),((768,18706,0,0),P768L18706S0O0.box),((768,18873,0,0),P768L18873S0O0.box),((768,18906,0,0),P768L18906S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L18131S3O0 : source (768,18131,3,0) = some P768L18131S3O0.box := by decide +kernel
theorem sourceP768L18131S4O0 : source (768,18131,4,0) = some P768L18131S4O0.box := by decide +kernel
theorem sourceP768L18131S5O0 : source (768,18131,5,0) = some P768L18131S5O0.box := by decide +kernel
theorem sourceP768L18131S7O0 : source (768,18131,7,0) = some P768L18131S7O0.box := by decide +kernel
theorem sourceP768L18131S8O0 : source (768,18131,8,0) = some P768L18131S8O0.box := by decide +kernel
theorem sourceP768L18152S0O0 : source (768,18152,0,0) = some P768L18152S0O0.box := by decide +kernel
theorem sourceP768L18152S1O0 : source (768,18152,1,0) = some P768L18152S1O0.box := by decide +kernel
theorem sourceP768L18152S2O0 : source (768,18152,2,0) = some P768L18152S2O0.box := by decide +kernel
theorem sourceP768L18152S3O0 : source (768,18152,3,0) = some P768L18152S3O0.box := by decide +kernel
theorem sourceP768L18424S0O0 : source (768,18424,0,0) = some P768L18424S0O0.box := by decide +kernel
theorem sourceP768L18450S0O0 : source (768,18450,0,0) = some P768L18450S0O0.box := by decide +kernel
theorem sourceP768L18652S2O0 : source (768,18652,2,0) = some P768L18652S2O0.box := by decide +kernel
theorem sourceP768L18652S4O0 : source (768,18652,4,0) = some P768L18652S4O0.box := by decide +kernel
theorem sourceP768L18706S0O0 : source (768,18706,0,0) = some P768L18706S0O0.box := by decide +kernel
theorem sourceP768L18873S0O0 : source (768,18873,0,0) = some P768L18873S0O0.box := by decide +kernel
theorem sourceP768L18906S0O0 : source (768,18906,0,0) = some P768L18906S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,18131,3,0) ∨ k = (768,18131,4,0) ∨ k = (768,18131,5,0) ∨ k = (768,18131,7,0) ∨ k = (768,18131,8,0) ∨ k = (768,18152,0,0) ∨ k = (768,18152,1,0) ∨ k = (768,18152,2,0) ∨ k = (768,18152,3,0) ∨ k = (768,18424,0,0) ∨ k = (768,18450,0,0) ∨ k = (768,18652,2,0) ∨ k = (768,18652,4,0) ∨ k = (768,18706,0,0) ∨ k = (768,18873,0,0) ∨ k = (768,18906,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L18131S3O0.box = b := Option.some.inj (sourceP768L18131S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0030.rowP768L18131S3O0 p w inside
  · subst k
    have same : P768L18131S4O0.box = b := Option.some.inj (sourceP768L18131S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0030.rowP768L18131S4O0 p w inside
  · subst k
    have same : P768L18131S5O0.box = b := Option.some.inj (sourceP768L18131S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0030.rowP768L18131S5O0 p w inside
  · subst k
    have same : P768L18131S7O0.box = b := Option.some.inj (sourceP768L18131S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0030.rowP768L18131S7O0 p w inside
  · subst k
    have same : P768L18131S8O0.box = b := Option.some.inj (sourceP768L18131S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0030.rowP768L18131S8O0 p w inside
  · subst k
    have same : P768L18152S0O0.box = b := Option.some.inj (sourceP768L18152S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0030.rowP768L18152S0O0 p w inside
  · subst k
    have same : P768L18152S1O0.box = b := Option.some.inj (sourceP768L18152S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0030.rowP768L18152S1O0 p w inside
  · subst k
    have same : P768L18152S2O0.box = b := Option.some.inj (sourceP768L18152S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0030.rowP768L18152S2O0 p w inside
  · subst k
    have same : P768L18152S3O0.box = b := Option.some.inj (sourceP768L18152S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0030.rowP768L18152S3O0 p w inside
  · subst k
    have same : P768L18424S0O0.box = b := Option.some.inj (sourceP768L18424S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0030.rowP768L18424S0O0 p w inside
  · subst k
    have same : P768L18450S0O0.box = b := Option.some.inj (sourceP768L18450S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0030.rowP768L18450S0O0 p w inside
  · subst k
    have same : P768L18652S2O0.box = b := Option.some.inj (sourceP768L18652S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0030.rowP768L18652S2O0 p w inside
  · subst k
    have same : P768L18652S4O0.box = b := Option.some.inj (sourceP768L18652S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0030.rowP768L18652S4O0 p w inside
  · subst k
    have same : P768L18706S0O0.box = b := Option.some.inj (sourceP768L18706S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0030.rowP768L18706S0O0 p w inside
  · subst k
    have same : P768L18873S0O0.box = b := Option.some.inj (sourceP768L18873S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0030.rowP768L18873S0O0 p w inside
  · subst k
    have same : P768L18906S0O0.box = b := Option.some.inj (sourceP768L18906S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0030.rowP768L18906S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0030
