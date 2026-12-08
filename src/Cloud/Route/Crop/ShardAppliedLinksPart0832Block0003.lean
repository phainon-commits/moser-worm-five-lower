import Cloud.Route.Crop.AppliedLinksPart0832Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0832Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((832,2861,0,0),P832L2861S0O0.box),((832,2997,0,0),P832L2997S0O0.box),((832,3031,0,0),P832L3031S0O0.box),((832,3031,1,0),P832L3031S1O0.box),((832,3123,1,0),P832L3123S1O0.box),((832,3125,0,0),P832L3125S0O0.box),((832,3125,1,0),P832L3125S1O0.box),((832,3470,5,0),P832L3470S5O0.box),((832,3470,6,0),P832L3470S6O0.box),((832,3470,11,0),P832L3470S11O0.box),((832,3505,2,0),P832L3505S2O0.box),((832,3505,3,0),P832L3505S3O0.box),((832,3507,1,0),P832L3507S1O0.box),((832,3508,2,0),P832L3508S2O0.box),((832,3513,1,0),P832L3513S1O0.box),((832,3513,2,0),P832L3513S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP832L2861S0O0 : source (832,2861,0,0) = some P832L2861S0O0.box := by decide +kernel
theorem sourceP832L2997S0O0 : source (832,2997,0,0) = some P832L2997S0O0.box := by decide +kernel
theorem sourceP832L3031S0O0 : source (832,3031,0,0) = some P832L3031S0O0.box := by decide +kernel
theorem sourceP832L3031S1O0 : source (832,3031,1,0) = some P832L3031S1O0.box := by decide +kernel
theorem sourceP832L3123S1O0 : source (832,3123,1,0) = some P832L3123S1O0.box := by decide +kernel
theorem sourceP832L3125S0O0 : source (832,3125,0,0) = some P832L3125S0O0.box := by decide +kernel
theorem sourceP832L3125S1O0 : source (832,3125,1,0) = some P832L3125S1O0.box := by decide +kernel
theorem sourceP832L3470S5O0 : source (832,3470,5,0) = some P832L3470S5O0.box := by decide +kernel
theorem sourceP832L3470S6O0 : source (832,3470,6,0) = some P832L3470S6O0.box := by decide +kernel
theorem sourceP832L3470S11O0 : source (832,3470,11,0) = some P832L3470S11O0.box := by decide +kernel
theorem sourceP832L3505S2O0 : source (832,3505,2,0) = some P832L3505S2O0.box := by decide +kernel
theorem sourceP832L3505S3O0 : source (832,3505,3,0) = some P832L3505S3O0.box := by decide +kernel
theorem sourceP832L3507S1O0 : source (832,3507,1,0) = some P832L3507S1O0.box := by decide +kernel
theorem sourceP832L3508S2O0 : source (832,3508,2,0) = some P832L3508S2O0.box := by decide +kernel
theorem sourceP832L3513S1O0 : source (832,3513,1,0) = some P832L3513S1O0.box := by decide +kernel
theorem sourceP832L3513S2O0 : source (832,3513,2,0) = some P832L3513S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (832,2861,0,0) ∨ k = (832,2997,0,0) ∨ k = (832,3031,0,0) ∨ k = (832,3031,1,0) ∨ k = (832,3123,1,0) ∨ k = (832,3125,0,0) ∨ k = (832,3125,1,0) ∨ k = (832,3470,5,0) ∨ k = (832,3470,6,0) ∨ k = (832,3470,11,0) ∨ k = (832,3505,2,0) ∨ k = (832,3505,3,0) ∨ k = (832,3507,1,0) ∨ k = (832,3508,2,0) ∨ k = (832,3513,1,0) ∨ k = (832,3513,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0832.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P832L2861S0O0.box = b := Option.some.inj (sourceP832L2861S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0003.rowP832L2861S0O0 p w inside
  · subst k
    have same : P832L2997S0O0.box = b := Option.some.inj (sourceP832L2997S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0003.rowP832L2997S0O0 p w inside
  · subst k
    have same : P832L3031S0O0.box = b := Option.some.inj (sourceP832L3031S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0003.rowP832L3031S0O0 p w inside
  · subst k
    have same : P832L3031S1O0.box = b := Option.some.inj (sourceP832L3031S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0003.rowP832L3031S1O0 p w inside
  · subst k
    have same : P832L3123S1O0.box = b := Option.some.inj (sourceP832L3123S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0003.rowP832L3123S1O0 p w inside
  · subst k
    have same : P832L3125S0O0.box = b := Option.some.inj (sourceP832L3125S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0003.rowP832L3125S0O0 p w inside
  · subst k
    have same : P832L3125S1O0.box = b := Option.some.inj (sourceP832L3125S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0003.rowP832L3125S1O0 p w inside
  · subst k
    have same : P832L3470S5O0.box = b := Option.some.inj (sourceP832L3470S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0003.rowP832L3470S5O0 p w inside
  · subst k
    have same : P832L3470S6O0.box = b := Option.some.inj (sourceP832L3470S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0003.rowP832L3470S6O0 p w inside
  · subst k
    have same : P832L3470S11O0.box = b := Option.some.inj (sourceP832L3470S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0003.rowP832L3470S11O0 p w inside
  · subst k
    have same : P832L3505S2O0.box = b := Option.some.inj (sourceP832L3505S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0003.rowP832L3505S2O0 p w inside
  · subst k
    have same : P832L3505S3O0.box = b := Option.some.inj (sourceP832L3505S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0003.rowP832L3505S3O0 p w inside
  · subst k
    have same : P832L3507S1O0.box = b := Option.some.inj (sourceP832L3507S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0003.rowP832L3507S1O0 p w inside
  · subst k
    have same : P832L3508S2O0.box = b := Option.some.inj (sourceP832L3508S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0003.rowP832L3508S2O0 p w inside
  · subst k
    have same : P832L3513S1O0.box = b := Option.some.inj (sourceP832L3513S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0003.rowP832L3513S1O0 p w inside
  · subst k
    have same : P832L3513S2O0.box = b := Option.some.inj (sourceP832L3513S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0003.rowP832L3513S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0832Block0003
