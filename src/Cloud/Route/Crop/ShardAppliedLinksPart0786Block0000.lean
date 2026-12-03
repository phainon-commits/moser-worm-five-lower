import Cloud.Route.Crop.AppliedLinksPart0786Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0786Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((786,86,0,0),P786L86S0O0.box),((786,86,1,0),P786L86S1O0.box),((786,86,2,0),P786L86S2O0.box),((786,86,3,0),P786L86S3O0.box),((786,86,4,0),P786L86S4O0.box),((786,86,5,0),P786L86S5O0.box),((786,86,6,0),P786L86S6O0.box),((786,86,7,0),P786L86S7O0.box),((786,86,8,0),P786L86S8O0.box),((786,86,9,0),P786L86S9O0.box),((786,86,10,0),P786L86S10O0.box),((786,86,11,0),P786L86S11O0.box),((786,86,12,0),P786L86S12O0.box),((786,403,0,0),P786L403S0O0.box),((786,403,6,0),P786L403S6O0.box),((786,831,2,0),P786L831S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP786L86S0O0 : source (786,86,0,0) = some P786L86S0O0.box := by decide +kernel
theorem sourceP786L86S1O0 : source (786,86,1,0) = some P786L86S1O0.box := by decide +kernel
theorem sourceP786L86S2O0 : source (786,86,2,0) = some P786L86S2O0.box := by decide +kernel
theorem sourceP786L86S3O0 : source (786,86,3,0) = some P786L86S3O0.box := by decide +kernel
theorem sourceP786L86S4O0 : source (786,86,4,0) = some P786L86S4O0.box := by decide +kernel
theorem sourceP786L86S5O0 : source (786,86,5,0) = some P786L86S5O0.box := by decide +kernel
theorem sourceP786L86S6O0 : source (786,86,6,0) = some P786L86S6O0.box := by decide +kernel
theorem sourceP786L86S7O0 : source (786,86,7,0) = some P786L86S7O0.box := by decide +kernel
theorem sourceP786L86S8O0 : source (786,86,8,0) = some P786L86S8O0.box := by decide +kernel
theorem sourceP786L86S9O0 : source (786,86,9,0) = some P786L86S9O0.box := by decide +kernel
theorem sourceP786L86S10O0 : source (786,86,10,0) = some P786L86S10O0.box := by decide +kernel
theorem sourceP786L86S11O0 : source (786,86,11,0) = some P786L86S11O0.box := by decide +kernel
theorem sourceP786L86S12O0 : source (786,86,12,0) = some P786L86S12O0.box := by decide +kernel
theorem sourceP786L403S0O0 : source (786,403,0,0) = some P786L403S0O0.box := by decide +kernel
theorem sourceP786L403S6O0 : source (786,403,6,0) = some P786L403S6O0.box := by decide +kernel
theorem sourceP786L831S2O0 : source (786,831,2,0) = some P786L831S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (786,86,0,0) ∨ k = (786,86,1,0) ∨ k = (786,86,2,0) ∨ k = (786,86,3,0) ∨ k = (786,86,4,0) ∨ k = (786,86,5,0) ∨ k = (786,86,6,0) ∨ k = (786,86,7,0) ∨ k = (786,86,8,0) ∨ k = (786,86,9,0) ∨ k = (786,86,10,0) ∨ k = (786,86,11,0) ∨ k = (786,86,12,0) ∨ k = (786,403,0,0) ∨ k = (786,403,6,0) ∨ k = (786,831,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0786.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P786L86S0O0.box = b := Option.some.inj (sourceP786L86S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0000.rowP786L86S0O0 p w inside
  · subst k
    have same : P786L86S1O0.box = b := Option.some.inj (sourceP786L86S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0000.rowP786L86S1O0 p w inside
  · subst k
    have same : P786L86S2O0.box = b := Option.some.inj (sourceP786L86S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0000.rowP786L86S2O0 p w inside
  · subst k
    have same : P786L86S3O0.box = b := Option.some.inj (sourceP786L86S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0000.rowP786L86S3O0 p w inside
  · subst k
    have same : P786L86S4O0.box = b := Option.some.inj (sourceP786L86S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0000.rowP786L86S4O0 p w inside
  · subst k
    have same : P786L86S5O0.box = b := Option.some.inj (sourceP786L86S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0000.rowP786L86S5O0 p w inside
  · subst k
    have same : P786L86S6O0.box = b := Option.some.inj (sourceP786L86S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0000.rowP786L86S6O0 p w inside
  · subst k
    have same : P786L86S7O0.box = b := Option.some.inj (sourceP786L86S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0000.rowP786L86S7O0 p w inside
  · subst k
    have same : P786L86S8O0.box = b := Option.some.inj (sourceP786L86S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0000.rowP786L86S8O0 p w inside
  · subst k
    have same : P786L86S9O0.box = b := Option.some.inj (sourceP786L86S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0000.rowP786L86S9O0 p w inside
  · subst k
    have same : P786L86S10O0.box = b := Option.some.inj (sourceP786L86S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0000.rowP786L86S10O0 p w inside
  · subst k
    have same : P786L86S11O0.box = b := Option.some.inj (sourceP786L86S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0000.rowP786L86S11O0 p w inside
  · subst k
    have same : P786L86S12O0.box = b := Option.some.inj (sourceP786L86S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0000.rowP786L86S12O0 p w inside
  · subst k
    have same : P786L403S0O0.box = b := Option.some.inj (sourceP786L403S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0000.rowP786L403S0O0 p w inside
  · subst k
    have same : P786L403S6O0.box = b := Option.some.inj (sourceP786L403S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0000.rowP786L403S6O0 p w inside
  · subst k
    have same : P786L831S2O0.box = b := Option.some.inj (sourceP786L831S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0000.rowP786L831S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0786Block0000
