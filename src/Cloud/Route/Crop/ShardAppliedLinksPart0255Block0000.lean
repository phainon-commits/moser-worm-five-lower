import Cloud.Route.Crop.AppliedLinksPart0255Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0255Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((255,3,0,0),P255L3S0O0.box),((255,3,1,0),P255L3S1O0.box),((255,3,2,0),P255L3S2O0.box),((255,3,3,0),P255L3S3O0.box),((255,365,0,0),P255L365S0O0.box),((255,365,1,0),P255L365S1O0.box),((255,365,2,0),P255L365S2O0.box),((255,365,3,0),P255L365S3O0.box),((255,365,4,0),P255L365S4O0.box),((255,365,5,0),P255L365S5O0.box),((255,365,6,0),P255L365S6O0.box),((255,365,7,0),P255L365S7O0.box),((255,365,8,0),P255L365S8O0.box),((255,365,9,0),P255L365S9O0.box),((255,365,10,0),P255L365S10O0.box),((255,365,11,0),P255L365S11O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP255L3S0O0 : source (255,3,0,0) = some P255L3S0O0.box := by decide +kernel
theorem sourceP255L3S1O0 : source (255,3,1,0) = some P255L3S1O0.box := by decide +kernel
theorem sourceP255L3S2O0 : source (255,3,2,0) = some P255L3S2O0.box := by decide +kernel
theorem sourceP255L3S3O0 : source (255,3,3,0) = some P255L3S3O0.box := by decide +kernel
theorem sourceP255L365S0O0 : source (255,365,0,0) = some P255L365S0O0.box := by decide +kernel
theorem sourceP255L365S1O0 : source (255,365,1,0) = some P255L365S1O0.box := by decide +kernel
theorem sourceP255L365S2O0 : source (255,365,2,0) = some P255L365S2O0.box := by decide +kernel
theorem sourceP255L365S3O0 : source (255,365,3,0) = some P255L365S3O0.box := by decide +kernel
theorem sourceP255L365S4O0 : source (255,365,4,0) = some P255L365S4O0.box := by decide +kernel
theorem sourceP255L365S5O0 : source (255,365,5,0) = some P255L365S5O0.box := by decide +kernel
theorem sourceP255L365S6O0 : source (255,365,6,0) = some P255L365S6O0.box := by decide +kernel
theorem sourceP255L365S7O0 : source (255,365,7,0) = some P255L365S7O0.box := by decide +kernel
theorem sourceP255L365S8O0 : source (255,365,8,0) = some P255L365S8O0.box := by decide +kernel
theorem sourceP255L365S9O0 : source (255,365,9,0) = some P255L365S9O0.box := by decide +kernel
theorem sourceP255L365S10O0 : source (255,365,10,0) = some P255L365S10O0.box := by decide +kernel
theorem sourceP255L365S11O0 : source (255,365,11,0) = some P255L365S11O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (255,3,0,0) ∨ k = (255,3,1,0) ∨ k = (255,3,2,0) ∨ k = (255,3,3,0) ∨ k = (255,365,0,0) ∨ k = (255,365,1,0) ∨ k = (255,365,2,0) ∨ k = (255,365,3,0) ∨ k = (255,365,4,0) ∨ k = (255,365,5,0) ∨ k = (255,365,6,0) ∨ k = (255,365,7,0) ∨ k = (255,365,8,0) ∨ k = (255,365,9,0) ∨ k = (255,365,10,0) ∨ k = (255,365,11,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0255.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P255L3S0O0.box = b := Option.some.inj (sourceP255L3S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0255Block0000.rowP255L3S0O0 p w inside
  · subst k
    have same : P255L3S1O0.box = b := Option.some.inj (sourceP255L3S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0255Block0000.rowP255L3S1O0 p w inside
  · subst k
    have same : P255L3S2O0.box = b := Option.some.inj (sourceP255L3S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0255Block0000.rowP255L3S2O0 p w inside
  · subst k
    have same : P255L3S3O0.box = b := Option.some.inj (sourceP255L3S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0255Block0000.rowP255L3S3O0 p w inside
  · subst k
    have same : P255L365S0O0.box = b := Option.some.inj (sourceP255L365S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0255Block0000.rowP255L365S0O0 p w inside
  · subst k
    have same : P255L365S1O0.box = b := Option.some.inj (sourceP255L365S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0255Block0000.rowP255L365S1O0 p w inside
  · subst k
    have same : P255L365S2O0.box = b := Option.some.inj (sourceP255L365S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0255Block0000.rowP255L365S2O0 p w inside
  · subst k
    have same : P255L365S3O0.box = b := Option.some.inj (sourceP255L365S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0255Block0000.rowP255L365S3O0 p w inside
  · subst k
    have same : P255L365S4O0.box = b := Option.some.inj (sourceP255L365S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0255Block0000.rowP255L365S4O0 p w inside
  · subst k
    have same : P255L365S5O0.box = b := Option.some.inj (sourceP255L365S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0255Block0000.rowP255L365S5O0 p w inside
  · subst k
    have same : P255L365S6O0.box = b := Option.some.inj (sourceP255L365S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0255Block0000.rowP255L365S6O0 p w inside
  · subst k
    have same : P255L365S7O0.box = b := Option.some.inj (sourceP255L365S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0255Block0000.rowP255L365S7O0 p w inside
  · subst k
    have same : P255L365S8O0.box = b := Option.some.inj (sourceP255L365S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0255Block0000.rowP255L365S8O0 p w inside
  · subst k
    have same : P255L365S9O0.box = b := Option.some.inj (sourceP255L365S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0255Block0000.rowP255L365S9O0 p w inside
  · subst k
    have same : P255L365S10O0.box = b := Option.some.inj (sourceP255L365S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0255Block0000.rowP255L365S10O0 p w inside
  · subst k
    have same : P255L365S11O0.box = b := Option.some.inj (sourceP255L365S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0255Block0000.rowP255L365S11O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0255Block0000
