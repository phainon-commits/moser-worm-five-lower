import Cloud.Route.Crop.AppliedLinksPart0655Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0655Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((655,3187,1,0),P655L3187S1O0.box),((655,3783,0,0),P655L3783S0O0.box),((655,3783,1,0),P655L3783S1O0.box),((655,3783,2,0),P655L3783S2O0.box),((655,3783,3,0),P655L3783S3O0.box),((655,3783,4,0),P655L3783S4O0.box),((655,3783,5,0),P655L3783S5O0.box),((655,3783,6,0),P655L3783S6O0.box),((655,3783,7,0),P655L3783S7O0.box),((655,3783,8,0),P655L3783S8O0.box),((655,3783,9,0),P655L3783S9O0.box),((655,3783,10,0),P655L3783S10O0.box),((655,3783,11,0),P655L3783S11O0.box),((655,3783,12,0),P655L3783S12O0.box),((655,3783,13,0),P655L3783S13O0.box),((655,3783,14,0),P655L3783S14O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP655L3187S1O0 : source (655,3187,1,0) = some P655L3187S1O0.box := by decide +kernel
theorem sourceP655L3783S0O0 : source (655,3783,0,0) = some P655L3783S0O0.box := by decide +kernel
theorem sourceP655L3783S1O0 : source (655,3783,1,0) = some P655L3783S1O0.box := by decide +kernel
theorem sourceP655L3783S2O0 : source (655,3783,2,0) = some P655L3783S2O0.box := by decide +kernel
theorem sourceP655L3783S3O0 : source (655,3783,3,0) = some P655L3783S3O0.box := by decide +kernel
theorem sourceP655L3783S4O0 : source (655,3783,4,0) = some P655L3783S4O0.box := by decide +kernel
theorem sourceP655L3783S5O0 : source (655,3783,5,0) = some P655L3783S5O0.box := by decide +kernel
theorem sourceP655L3783S6O0 : source (655,3783,6,0) = some P655L3783S6O0.box := by decide +kernel
theorem sourceP655L3783S7O0 : source (655,3783,7,0) = some P655L3783S7O0.box := by decide +kernel
theorem sourceP655L3783S8O0 : source (655,3783,8,0) = some P655L3783S8O0.box := by decide +kernel
theorem sourceP655L3783S9O0 : source (655,3783,9,0) = some P655L3783S9O0.box := by decide +kernel
theorem sourceP655L3783S10O0 : source (655,3783,10,0) = some P655L3783S10O0.box := by decide +kernel
theorem sourceP655L3783S11O0 : source (655,3783,11,0) = some P655L3783S11O0.box := by decide +kernel
theorem sourceP655L3783S12O0 : source (655,3783,12,0) = some P655L3783S12O0.box := by decide +kernel
theorem sourceP655L3783S13O0 : source (655,3783,13,0) = some P655L3783S13O0.box := by decide +kernel
theorem sourceP655L3783S14O0 : source (655,3783,14,0) = some P655L3783S14O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (655,3187,1,0) ∨ k = (655,3783,0,0) ∨ k = (655,3783,1,0) ∨ k = (655,3783,2,0) ∨ k = (655,3783,3,0) ∨ k = (655,3783,4,0) ∨ k = (655,3783,5,0) ∨ k = (655,3783,6,0) ∨ k = (655,3783,7,0) ∨ k = (655,3783,8,0) ∨ k = (655,3783,9,0) ∨ k = (655,3783,10,0) ∨ k = (655,3783,11,0) ∨ k = (655,3783,12,0) ∨ k = (655,3783,13,0) ∨ k = (655,3783,14,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0655.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P655L3187S1O0.box = b := Option.some.inj (sourceP655L3187S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0002.rowP655L3187S1O0 p w inside
  · subst k
    have same : P655L3783S0O0.box = b := Option.some.inj (sourceP655L3783S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0002.rowP655L3783S0O0 p w inside
  · subst k
    have same : P655L3783S1O0.box = b := Option.some.inj (sourceP655L3783S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0002.rowP655L3783S1O0 p w inside
  · subst k
    have same : P655L3783S2O0.box = b := Option.some.inj (sourceP655L3783S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0002.rowP655L3783S2O0 p w inside
  · subst k
    have same : P655L3783S3O0.box = b := Option.some.inj (sourceP655L3783S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0002.rowP655L3783S3O0 p w inside
  · subst k
    have same : P655L3783S4O0.box = b := Option.some.inj (sourceP655L3783S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0002.rowP655L3783S4O0 p w inside
  · subst k
    have same : P655L3783S5O0.box = b := Option.some.inj (sourceP655L3783S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0002.rowP655L3783S5O0 p w inside
  · subst k
    have same : P655L3783S6O0.box = b := Option.some.inj (sourceP655L3783S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0002.rowP655L3783S6O0 p w inside
  · subst k
    have same : P655L3783S7O0.box = b := Option.some.inj (sourceP655L3783S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0002.rowP655L3783S7O0 p w inside
  · subst k
    have same : P655L3783S8O0.box = b := Option.some.inj (sourceP655L3783S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0002.rowP655L3783S8O0 p w inside
  · subst k
    have same : P655L3783S9O0.box = b := Option.some.inj (sourceP655L3783S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0002.rowP655L3783S9O0 p w inside
  · subst k
    have same : P655L3783S10O0.box = b := Option.some.inj (sourceP655L3783S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0002.rowP655L3783S10O0 p w inside
  · subst k
    have same : P655L3783S11O0.box = b := Option.some.inj (sourceP655L3783S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0002.rowP655L3783S11O0 p w inside
  · subst k
    have same : P655L3783S12O0.box = b := Option.some.inj (sourceP655L3783S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0002.rowP655L3783S12O0 p w inside
  · subst k
    have same : P655L3783S13O0.box = b := Option.some.inj (sourceP655L3783S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0002.rowP655L3783S13O0 p w inside
  · subst k
    have same : P655L3783S14O0.box = b := Option.some.inj (sourceP655L3783S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0002.rowP655L3783S14O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0655Block0002
