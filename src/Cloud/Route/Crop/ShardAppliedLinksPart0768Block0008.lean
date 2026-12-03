import Cloud.Route.Crop.AppliedLinksPart0768Block0008
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,4797,0,0),P768L4797S0O0.box),((768,4797,1,0),P768L4797S1O0.box),((768,4836,0,0),P768L4836S0O0.box),((768,5086,2,0),P768L5086S2O0.box),((768,5109,0,0),P768L5109S0O0.box),((768,5461,0,0),P768L5461S0O0.box),((768,5487,0,0),P768L5487S0O0.box),((768,5552,0,0),P768L5552S0O0.box),((768,5552,1,0),P768L5552S1O0.box),((768,5836,0,0),P768L5836S0O0.box),((768,5836,5,0),P768L5836S5O0.box),((768,6053,0,0),P768L6053S0O0.box),((768,6053,1,0),P768L6053S1O0.box),((768,6156,0,0),P768L6156S0O0.box),((768,6156,1,0),P768L6156S1O0.box),((768,6156,2,0),P768L6156S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L4797S0O0 : source (768,4797,0,0) = some P768L4797S0O0.box := by decide +kernel
theorem sourceP768L4797S1O0 : source (768,4797,1,0) = some P768L4797S1O0.box := by decide +kernel
theorem sourceP768L4836S0O0 : source (768,4836,0,0) = some P768L4836S0O0.box := by decide +kernel
theorem sourceP768L5086S2O0 : source (768,5086,2,0) = some P768L5086S2O0.box := by decide +kernel
theorem sourceP768L5109S0O0 : source (768,5109,0,0) = some P768L5109S0O0.box := by decide +kernel
theorem sourceP768L5461S0O0 : source (768,5461,0,0) = some P768L5461S0O0.box := by decide +kernel
theorem sourceP768L5487S0O0 : source (768,5487,0,0) = some P768L5487S0O0.box := by decide +kernel
theorem sourceP768L5552S0O0 : source (768,5552,0,0) = some P768L5552S0O0.box := by decide +kernel
theorem sourceP768L5552S1O0 : source (768,5552,1,0) = some P768L5552S1O0.box := by decide +kernel
theorem sourceP768L5836S0O0 : source (768,5836,0,0) = some P768L5836S0O0.box := by decide +kernel
theorem sourceP768L5836S5O0 : source (768,5836,5,0) = some P768L5836S5O0.box := by decide +kernel
theorem sourceP768L6053S0O0 : source (768,6053,0,0) = some P768L6053S0O0.box := by decide +kernel
theorem sourceP768L6053S1O0 : source (768,6053,1,0) = some P768L6053S1O0.box := by decide +kernel
theorem sourceP768L6156S0O0 : source (768,6156,0,0) = some P768L6156S0O0.box := by decide +kernel
theorem sourceP768L6156S1O0 : source (768,6156,1,0) = some P768L6156S1O0.box := by decide +kernel
theorem sourceP768L6156S2O0 : source (768,6156,2,0) = some P768L6156S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,4797,0,0) ∨ k = (768,4797,1,0) ∨ k = (768,4836,0,0) ∨ k = (768,5086,2,0) ∨ k = (768,5109,0,0) ∨ k = (768,5461,0,0) ∨ k = (768,5487,0,0) ∨ k = (768,5552,0,0) ∨ k = (768,5552,1,0) ∨ k = (768,5836,0,0) ∨ k = (768,5836,5,0) ∨ k = (768,6053,0,0) ∨ k = (768,6053,1,0) ∨ k = (768,6156,0,0) ∨ k = (768,6156,1,0) ∨ k = (768,6156,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L4797S0O0.box = b := Option.some.inj (sourceP768L4797S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0008.rowP768L4797S0O0 p w inside
  · subst k
    have same : P768L4797S1O0.box = b := Option.some.inj (sourceP768L4797S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0008.rowP768L4797S1O0 p w inside
  · subst k
    have same : P768L4836S0O0.box = b := Option.some.inj (sourceP768L4836S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0008.rowP768L4836S0O0 p w inside
  · subst k
    have same : P768L5086S2O0.box = b := Option.some.inj (sourceP768L5086S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0008.rowP768L5086S2O0 p w inside
  · subst k
    have same : P768L5109S0O0.box = b := Option.some.inj (sourceP768L5109S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0008.rowP768L5109S0O0 p w inside
  · subst k
    have same : P768L5461S0O0.box = b := Option.some.inj (sourceP768L5461S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0008.rowP768L5461S0O0 p w inside
  · subst k
    have same : P768L5487S0O0.box = b := Option.some.inj (sourceP768L5487S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0008.rowP768L5487S0O0 p w inside
  · subst k
    have same : P768L5552S0O0.box = b := Option.some.inj (sourceP768L5552S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0008.rowP768L5552S0O0 p w inside
  · subst k
    have same : P768L5552S1O0.box = b := Option.some.inj (sourceP768L5552S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0008.rowP768L5552S1O0 p w inside
  · subst k
    have same : P768L5836S0O0.box = b := Option.some.inj (sourceP768L5836S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0008.rowP768L5836S0O0 p w inside
  · subst k
    have same : P768L5836S5O0.box = b := Option.some.inj (sourceP768L5836S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0008.rowP768L5836S5O0 p w inside
  · subst k
    have same : P768L6053S0O0.box = b := Option.some.inj (sourceP768L6053S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0008.rowP768L6053S0O0 p w inside
  · subst k
    have same : P768L6053S1O0.box = b := Option.some.inj (sourceP768L6053S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0008.rowP768L6053S1O0 p w inside
  · subst k
    have same : P768L6156S0O0.box = b := Option.some.inj (sourceP768L6156S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0008.rowP768L6156S0O0 p w inside
  · subst k
    have same : P768L6156S1O0.box = b := Option.some.inj (sourceP768L6156S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0008.rowP768L6156S1O0 p w inside
  · subst k
    have same : P768L6156S2O0.box = b := Option.some.inj (sourceP768L6156S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0008.rowP768L6156S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0008
