import Cloud.Route.Crop.AppliedLinksPart0768Block0194
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0194
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,29288,3,0),P768L29288S3O0.box),((768,29300,0,0),P768L29300S0O0.box),((768,29300,1,0),P768L29300S1O0.box),((768,29300,2,0),P768L29300S2O0.box),((768,29300,8,0),P768L29300S8O0.box),((768,29303,6,0),P768L29303S6O0.box),((768,29303,14,0),P768L29303S14O0.box),((768,29303,23,0),P768L29303S23O0.box),((768,29303,24,0),P768L29303S24O0.box),((768,29303,27,0),P768L29303S27O0.box),((768,29305,9,0),P768L29305S9O0.box),((768,29305,10,0),P768L29305S10O0.box),((768,29305,11,0),P768L29305S11O0.box),((768,29305,12,0),P768L29305S12O0.box),((768,29305,16,0),P768L29305S16O0.box),((768,29305,17,0),P768L29305S17O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L29288S3O0 : source (768,29288,3,0) = some P768L29288S3O0.box := by decide +kernel
theorem sourceP768L29300S0O0 : source (768,29300,0,0) = some P768L29300S0O0.box := by decide +kernel
theorem sourceP768L29300S1O0 : source (768,29300,1,0) = some P768L29300S1O0.box := by decide +kernel
theorem sourceP768L29300S2O0 : source (768,29300,2,0) = some P768L29300S2O0.box := by decide +kernel
theorem sourceP768L29300S8O0 : source (768,29300,8,0) = some P768L29300S8O0.box := by decide +kernel
theorem sourceP768L29303S6O0 : source (768,29303,6,0) = some P768L29303S6O0.box := by decide +kernel
theorem sourceP768L29303S14O0 : source (768,29303,14,0) = some P768L29303S14O0.box := by decide +kernel
theorem sourceP768L29303S23O0 : source (768,29303,23,0) = some P768L29303S23O0.box := by decide +kernel
theorem sourceP768L29303S24O0 : source (768,29303,24,0) = some P768L29303S24O0.box := by decide +kernel
theorem sourceP768L29303S27O0 : source (768,29303,27,0) = some P768L29303S27O0.box := by decide +kernel
theorem sourceP768L29305S9O0 : source (768,29305,9,0) = some P768L29305S9O0.box := by decide +kernel
theorem sourceP768L29305S10O0 : source (768,29305,10,0) = some P768L29305S10O0.box := by decide +kernel
theorem sourceP768L29305S11O0 : source (768,29305,11,0) = some P768L29305S11O0.box := by decide +kernel
theorem sourceP768L29305S12O0 : source (768,29305,12,0) = some P768L29305S12O0.box := by decide +kernel
theorem sourceP768L29305S16O0 : source (768,29305,16,0) = some P768L29305S16O0.box := by decide +kernel
theorem sourceP768L29305S17O0 : source (768,29305,17,0) = some P768L29305S17O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,29288,3,0) ∨ k = (768,29300,0,0) ∨ k = (768,29300,1,0) ∨ k = (768,29300,2,0) ∨ k = (768,29300,8,0) ∨ k = (768,29303,6,0) ∨ k = (768,29303,14,0) ∨ k = (768,29303,23,0) ∨ k = (768,29303,24,0) ∨ k = (768,29303,27,0) ∨ k = (768,29305,9,0) ∨ k = (768,29305,10,0) ∨ k = (768,29305,11,0) ∨ k = (768,29305,12,0) ∨ k = (768,29305,16,0) ∨ k = (768,29305,17,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L29288S3O0.box = b := Option.some.inj (sourceP768L29288S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0194.rowP768L29288S3O0 p w inside
  · subst k
    have same : P768L29300S0O0.box = b := Option.some.inj (sourceP768L29300S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0194.rowP768L29300S0O0 p w inside
  · subst k
    have same : P768L29300S1O0.box = b := Option.some.inj (sourceP768L29300S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0194.rowP768L29300S1O0 p w inside
  · subst k
    have same : P768L29300S2O0.box = b := Option.some.inj (sourceP768L29300S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0194.rowP768L29300S2O0 p w inside
  · subst k
    have same : P768L29300S8O0.box = b := Option.some.inj (sourceP768L29300S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0194.rowP768L29300S8O0 p w inside
  · subst k
    have same : P768L29303S6O0.box = b := Option.some.inj (sourceP768L29303S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0194.rowP768L29303S6O0 p w inside
  · subst k
    have same : P768L29303S14O0.box = b := Option.some.inj (sourceP768L29303S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0194.rowP768L29303S14O0 p w inside
  · subst k
    have same : P768L29303S23O0.box = b := Option.some.inj (sourceP768L29303S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0194.rowP768L29303S23O0 p w inside
  · subst k
    have same : P768L29303S24O0.box = b := Option.some.inj (sourceP768L29303S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0194.rowP768L29303S24O0 p w inside
  · subst k
    have same : P768L29303S27O0.box = b := Option.some.inj (sourceP768L29303S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0194.rowP768L29303S27O0 p w inside
  · subst k
    have same : P768L29305S9O0.box = b := Option.some.inj (sourceP768L29305S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0194.rowP768L29305S9O0 p w inside
  · subst k
    have same : P768L29305S10O0.box = b := Option.some.inj (sourceP768L29305S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0194.rowP768L29305S10O0 p w inside
  · subst k
    have same : P768L29305S11O0.box = b := Option.some.inj (sourceP768L29305S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0194.rowP768L29305S11O0 p w inside
  · subst k
    have same : P768L29305S12O0.box = b := Option.some.inj (sourceP768L29305S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0194.rowP768L29305S12O0 p w inside
  · subst k
    have same : P768L29305S16O0.box = b := Option.some.inj (sourceP768L29305S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0194.rowP768L29305S16O0 p w inside
  · subst k
    have same : P768L29305S17O0.box = b := Option.some.inj (sourceP768L29305S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0194.rowP768L29305S17O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0194
