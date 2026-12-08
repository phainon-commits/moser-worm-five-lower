import Cloud.Route.Crop.AppliedLinksPart0000Block0030
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0030
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,10172,7,0),P0L10172S7O0.box),((0,10172,8,0),P0L10172S8O0.box),((0,10172,9,0),P0L10172S9O0.box),((0,10181,0,0),P0L10181S0O0.box),((0,10181,1,0),P0L10181S1O0.box),((0,10418,0,0),P0L10418S0O0.box),((0,10473,0,0),P0L10473S0O0.box),((0,10473,2,0),P0L10473S2O0.box),((0,10473,3,0),P0L10473S3O0.box),((0,10473,4,0),P0L10473S4O0.box),((0,10473,5,0),P0L10473S5O0.box),((0,10473,6,0),P0L10473S6O0.box),((0,10473,7,0),P0L10473S7O0.box),((0,10473,8,0),P0L10473S8O0.box),((0,10536,2,0),P0L10536S2O0.box),((0,10536,3,0),P0L10536S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L10172S7O0 : source (0,10172,7,0) = some P0L10172S7O0.box := by decide +kernel
theorem sourceP0L10172S8O0 : source (0,10172,8,0) = some P0L10172S8O0.box := by decide +kernel
theorem sourceP0L10172S9O0 : source (0,10172,9,0) = some P0L10172S9O0.box := by decide +kernel
theorem sourceP0L10181S0O0 : source (0,10181,0,0) = some P0L10181S0O0.box := by decide +kernel
theorem sourceP0L10181S1O0 : source (0,10181,1,0) = some P0L10181S1O0.box := by decide +kernel
theorem sourceP0L10418S0O0 : source (0,10418,0,0) = some P0L10418S0O0.box := by decide +kernel
theorem sourceP0L10473S0O0 : source (0,10473,0,0) = some P0L10473S0O0.box := by decide +kernel
theorem sourceP0L10473S2O0 : source (0,10473,2,0) = some P0L10473S2O0.box := by decide +kernel
theorem sourceP0L10473S3O0 : source (0,10473,3,0) = some P0L10473S3O0.box := by decide +kernel
theorem sourceP0L10473S4O0 : source (0,10473,4,0) = some P0L10473S4O0.box := by decide +kernel
theorem sourceP0L10473S5O0 : source (0,10473,5,0) = some P0L10473S5O0.box := by decide +kernel
theorem sourceP0L10473S6O0 : source (0,10473,6,0) = some P0L10473S6O0.box := by decide +kernel
theorem sourceP0L10473S7O0 : source (0,10473,7,0) = some P0L10473S7O0.box := by decide +kernel
theorem sourceP0L10473S8O0 : source (0,10473,8,0) = some P0L10473S8O0.box := by decide +kernel
theorem sourceP0L10536S2O0 : source (0,10536,2,0) = some P0L10536S2O0.box := by decide +kernel
theorem sourceP0L10536S3O0 : source (0,10536,3,0) = some P0L10536S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,10172,7,0) ∨ k = (0,10172,8,0) ∨ k = (0,10172,9,0) ∨ k = (0,10181,0,0) ∨ k = (0,10181,1,0) ∨ k = (0,10418,0,0) ∨ k = (0,10473,0,0) ∨ k = (0,10473,2,0) ∨ k = (0,10473,3,0) ∨ k = (0,10473,4,0) ∨ k = (0,10473,5,0) ∨ k = (0,10473,6,0) ∨ k = (0,10473,7,0) ∨ k = (0,10473,8,0) ∨ k = (0,10536,2,0) ∨ k = (0,10536,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L10172S7O0.box = b := Option.some.inj (sourceP0L10172S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0030.rowP0L10172S7O0 p w inside
  · subst k
    have same : P0L10172S8O0.box = b := Option.some.inj (sourceP0L10172S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0030.rowP0L10172S8O0 p w inside
  · subst k
    have same : P0L10172S9O0.box = b := Option.some.inj (sourceP0L10172S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0030.rowP0L10172S9O0 p w inside
  · subst k
    have same : P0L10181S0O0.box = b := Option.some.inj (sourceP0L10181S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0030.rowP0L10181S0O0 p w inside
  · subst k
    have same : P0L10181S1O0.box = b := Option.some.inj (sourceP0L10181S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0030.rowP0L10181S1O0 p w inside
  · subst k
    have same : P0L10418S0O0.box = b := Option.some.inj (sourceP0L10418S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0030.rowP0L10418S0O0 p w inside
  · subst k
    have same : P0L10473S0O0.box = b := Option.some.inj (sourceP0L10473S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0030.rowP0L10473S0O0 p w inside
  · subst k
    have same : P0L10473S2O0.box = b := Option.some.inj (sourceP0L10473S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0030.rowP0L10473S2O0 p w inside
  · subst k
    have same : P0L10473S3O0.box = b := Option.some.inj (sourceP0L10473S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0030.rowP0L10473S3O0 p w inside
  · subst k
    have same : P0L10473S4O0.box = b := Option.some.inj (sourceP0L10473S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0030.rowP0L10473S4O0 p w inside
  · subst k
    have same : P0L10473S5O0.box = b := Option.some.inj (sourceP0L10473S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0030.rowP0L10473S5O0 p w inside
  · subst k
    have same : P0L10473S6O0.box = b := Option.some.inj (sourceP0L10473S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0030.rowP0L10473S6O0 p w inside
  · subst k
    have same : P0L10473S7O0.box = b := Option.some.inj (sourceP0L10473S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0030.rowP0L10473S7O0 p w inside
  · subst k
    have same : P0L10473S8O0.box = b := Option.some.inj (sourceP0L10473S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0030.rowP0L10473S8O0 p w inside
  · subst k
    have same : P0L10536S2O0.box = b := Option.some.inj (sourceP0L10536S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0030.rowP0L10536S2O0 p w inside
  · subst k
    have same : P0L10536S3O0.box = b := Option.some.inj (sourceP0L10536S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0030.rowP0L10536S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0030
