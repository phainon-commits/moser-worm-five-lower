import Cloud.Route.Crop.AppliedLinksPart0992Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0992Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((992,29,1,0),P992L29S1O0.box),((992,29,2,0),P992L29S2O0.box),((992,29,4,0),P992L29S4O0.box),((992,29,5,0),P992L29S5O0.box),((992,29,6,0),P992L29S6O0.box),((992,29,7,0),P992L29S7O0.box),((992,29,8,0),P992L29S8O0.box),((992,29,9,0),P992L29S9O0.box),((992,29,10,0),P992L29S10O0.box),((992,29,11,0),P992L29S11O0.box),((992,29,13,0),P992L29S13O0.box),((992,29,14,0),P992L29S14O0.box),((992,29,15,0),P992L29S15O0.box),((992,44,0,0),P992L44S0O0.box),((992,44,4,0),P992L44S4O0.box),((992,44,5,0),P992L44S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP992L29S1O0 : source (992,29,1,0) = some P992L29S1O0.box := by decide +kernel
theorem sourceP992L29S2O0 : source (992,29,2,0) = some P992L29S2O0.box := by decide +kernel
theorem sourceP992L29S4O0 : source (992,29,4,0) = some P992L29S4O0.box := by decide +kernel
theorem sourceP992L29S5O0 : source (992,29,5,0) = some P992L29S5O0.box := by decide +kernel
theorem sourceP992L29S6O0 : source (992,29,6,0) = some P992L29S6O0.box := by decide +kernel
theorem sourceP992L29S7O0 : source (992,29,7,0) = some P992L29S7O0.box := by decide +kernel
theorem sourceP992L29S8O0 : source (992,29,8,0) = some P992L29S8O0.box := by decide +kernel
theorem sourceP992L29S9O0 : source (992,29,9,0) = some P992L29S9O0.box := by decide +kernel
theorem sourceP992L29S10O0 : source (992,29,10,0) = some P992L29S10O0.box := by decide +kernel
theorem sourceP992L29S11O0 : source (992,29,11,0) = some P992L29S11O0.box := by decide +kernel
theorem sourceP992L29S13O0 : source (992,29,13,0) = some P992L29S13O0.box := by decide +kernel
theorem sourceP992L29S14O0 : source (992,29,14,0) = some P992L29S14O0.box := by decide +kernel
theorem sourceP992L29S15O0 : source (992,29,15,0) = some P992L29S15O0.box := by decide +kernel
theorem sourceP992L44S0O0 : source (992,44,0,0) = some P992L44S0O0.box := by decide +kernel
theorem sourceP992L44S4O0 : source (992,44,4,0) = some P992L44S4O0.box := by decide +kernel
theorem sourceP992L44S5O0 : source (992,44,5,0) = some P992L44S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (992,29,1,0) ∨ k = (992,29,2,0) ∨ k = (992,29,4,0) ∨ k = (992,29,5,0) ∨ k = (992,29,6,0) ∨ k = (992,29,7,0) ∨ k = (992,29,8,0) ∨ k = (992,29,9,0) ∨ k = (992,29,10,0) ∨ k = (992,29,11,0) ∨ k = (992,29,13,0) ∨ k = (992,29,14,0) ∨ k = (992,29,15,0) ∨ k = (992,44,0,0) ∨ k = (992,44,4,0) ∨ k = (992,44,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0992.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P992L29S1O0.box = b := Option.some.inj (sourceP992L29S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0000.rowP992L29S1O0 p w inside
  · subst k
    have same : P992L29S2O0.box = b := Option.some.inj (sourceP992L29S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0000.rowP992L29S2O0 p w inside
  · subst k
    have same : P992L29S4O0.box = b := Option.some.inj (sourceP992L29S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0000.rowP992L29S4O0 p w inside
  · subst k
    have same : P992L29S5O0.box = b := Option.some.inj (sourceP992L29S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0000.rowP992L29S5O0 p w inside
  · subst k
    have same : P992L29S6O0.box = b := Option.some.inj (sourceP992L29S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0000.rowP992L29S6O0 p w inside
  · subst k
    have same : P992L29S7O0.box = b := Option.some.inj (sourceP992L29S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0000.rowP992L29S7O0 p w inside
  · subst k
    have same : P992L29S8O0.box = b := Option.some.inj (sourceP992L29S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0000.rowP992L29S8O0 p w inside
  · subst k
    have same : P992L29S9O0.box = b := Option.some.inj (sourceP992L29S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0000.rowP992L29S9O0 p w inside
  · subst k
    have same : P992L29S10O0.box = b := Option.some.inj (sourceP992L29S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0000.rowP992L29S10O0 p w inside
  · subst k
    have same : P992L29S11O0.box = b := Option.some.inj (sourceP992L29S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0000.rowP992L29S11O0 p w inside
  · subst k
    have same : P992L29S13O0.box = b := Option.some.inj (sourceP992L29S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0000.rowP992L29S13O0 p w inside
  · subst k
    have same : P992L29S14O0.box = b := Option.some.inj (sourceP992L29S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0000.rowP992L29S14O0 p w inside
  · subst k
    have same : P992L29S15O0.box = b := Option.some.inj (sourceP992L29S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0000.rowP992L29S15O0 p w inside
  · subst k
    have same : P992L44S0O0.box = b := Option.some.inj (sourceP992L44S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0000.rowP992L44S0O0 p w inside
  · subst k
    have same : P992L44S4O0.box = b := Option.some.inj (sourceP992L44S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0000.rowP992L44S4O0 p w inside
  · subst k
    have same : P992L44S5O0.box = b := Option.some.inj (sourceP992L44S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0992Block0000.rowP992L44S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0992Block0000
