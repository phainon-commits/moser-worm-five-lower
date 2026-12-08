import Cloud.Route.Crop.AppliedLinksPart0768Block0161
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0161
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27775,46,0),P768L27775S46O0.box),((768,27779,14,0),P768L27779S14O0.box),((768,27779,15,0),P768L27779S15O0.box),((768,27781,13,0),P768L27781S13O0.box),((768,27781,15,0),P768L27781S15O0.box),((768,27783,10,0),P768L27783S10O0.box),((768,27783,12,0),P768L27783S12O0.box),((768,27783,13,0),P768L27783S13O0.box),((768,27783,14,0),P768L27783S14O0.box),((768,27784,6,0),P768L27784S6O0.box),((768,27784,15,0),P768L27784S15O0.box),((768,27784,17,0),P768L27784S17O0.box),((768,27789,5,0),P768L27789S5O0.box),((768,27797,1,0),P768L27797S1O0.box),((768,27797,2,0),P768L27797S2O0.box),((768,27797,3,0),P768L27797S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27775S46O0 : source (768,27775,46,0) = some P768L27775S46O0.box := by decide +kernel
theorem sourceP768L27779S14O0 : source (768,27779,14,0) = some P768L27779S14O0.box := by decide +kernel
theorem sourceP768L27779S15O0 : source (768,27779,15,0) = some P768L27779S15O0.box := by decide +kernel
theorem sourceP768L27781S13O0 : source (768,27781,13,0) = some P768L27781S13O0.box := by decide +kernel
theorem sourceP768L27781S15O0 : source (768,27781,15,0) = some P768L27781S15O0.box := by decide +kernel
theorem sourceP768L27783S10O0 : source (768,27783,10,0) = some P768L27783S10O0.box := by decide +kernel
theorem sourceP768L27783S12O0 : source (768,27783,12,0) = some P768L27783S12O0.box := by decide +kernel
theorem sourceP768L27783S13O0 : source (768,27783,13,0) = some P768L27783S13O0.box := by decide +kernel
theorem sourceP768L27783S14O0 : source (768,27783,14,0) = some P768L27783S14O0.box := by decide +kernel
theorem sourceP768L27784S6O0 : source (768,27784,6,0) = some P768L27784S6O0.box := by decide +kernel
theorem sourceP768L27784S15O0 : source (768,27784,15,0) = some P768L27784S15O0.box := by decide +kernel
theorem sourceP768L27784S17O0 : source (768,27784,17,0) = some P768L27784S17O0.box := by decide +kernel
theorem sourceP768L27789S5O0 : source (768,27789,5,0) = some P768L27789S5O0.box := by decide +kernel
theorem sourceP768L27797S1O0 : source (768,27797,1,0) = some P768L27797S1O0.box := by decide +kernel
theorem sourceP768L27797S2O0 : source (768,27797,2,0) = some P768L27797S2O0.box := by decide +kernel
theorem sourceP768L27797S3O0 : source (768,27797,3,0) = some P768L27797S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27775,46,0) ∨ k = (768,27779,14,0) ∨ k = (768,27779,15,0) ∨ k = (768,27781,13,0) ∨ k = (768,27781,15,0) ∨ k = (768,27783,10,0) ∨ k = (768,27783,12,0) ∨ k = (768,27783,13,0) ∨ k = (768,27783,14,0) ∨ k = (768,27784,6,0) ∨ k = (768,27784,15,0) ∨ k = (768,27784,17,0) ∨ k = (768,27789,5,0) ∨ k = (768,27797,1,0) ∨ k = (768,27797,2,0) ∨ k = (768,27797,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27775S46O0.box = b := Option.some.inj (sourceP768L27775S46O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0161.rowP768L27775S46O0 p w inside
  · subst k
    have same : P768L27779S14O0.box = b := Option.some.inj (sourceP768L27779S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0161.rowP768L27779S14O0 p w inside
  · subst k
    have same : P768L27779S15O0.box = b := Option.some.inj (sourceP768L27779S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0161.rowP768L27779S15O0 p w inside
  · subst k
    have same : P768L27781S13O0.box = b := Option.some.inj (sourceP768L27781S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0161.rowP768L27781S13O0 p w inside
  · subst k
    have same : P768L27781S15O0.box = b := Option.some.inj (sourceP768L27781S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0161.rowP768L27781S15O0 p w inside
  · subst k
    have same : P768L27783S10O0.box = b := Option.some.inj (sourceP768L27783S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0161.rowP768L27783S10O0 p w inside
  · subst k
    have same : P768L27783S12O0.box = b := Option.some.inj (sourceP768L27783S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0161.rowP768L27783S12O0 p w inside
  · subst k
    have same : P768L27783S13O0.box = b := Option.some.inj (sourceP768L27783S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0161.rowP768L27783S13O0 p w inside
  · subst k
    have same : P768L27783S14O0.box = b := Option.some.inj (sourceP768L27783S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0161.rowP768L27783S14O0 p w inside
  · subst k
    have same : P768L27784S6O0.box = b := Option.some.inj (sourceP768L27784S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0161.rowP768L27784S6O0 p w inside
  · subst k
    have same : P768L27784S15O0.box = b := Option.some.inj (sourceP768L27784S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0161.rowP768L27784S15O0 p w inside
  · subst k
    have same : P768L27784S17O0.box = b := Option.some.inj (sourceP768L27784S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0161.rowP768L27784S17O0 p w inside
  · subst k
    have same : P768L27789S5O0.box = b := Option.some.inj (sourceP768L27789S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0161.rowP768L27789S5O0 p w inside
  · subst k
    have same : P768L27797S1O0.box = b := Option.some.inj (sourceP768L27797S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0161.rowP768L27797S1O0 p w inside
  · subst k
    have same : P768L27797S2O0.box = b := Option.some.inj (sourceP768L27797S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0161.rowP768L27797S2O0 p w inside
  · subst k
    have same : P768L27797S3O0.box = b := Option.some.inj (sourceP768L27797S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0161.rowP768L27797S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0161
