import Cloud.Route.Crop.AppliedLinksPart0848Block0013
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((848,3903,1,0),P848L3903S1O0.box),((848,3917,1,0),P848L3917S1O0.box),((848,3935,0,0),P848L3935S0O0.box),((848,3935,2,0),P848L3935S2O0.box),((848,3965,0,0),P848L3965S0O0.box),((848,3965,2,0),P848L3965S2O0.box),((848,3966,0,0),P848L3966S0O0.box),((848,3966,1,0),P848L3966S1O0.box),((848,3966,2,0),P848L3966S2O0.box),((848,3966,5,0),P848L3966S5O0.box),((848,3980,0,0),P848L3980S0O0.box),((848,3980,1,0),P848L3980S1O0.box),((848,4029,1,0),P848L4029S1O0.box),((848,4029,2,0),P848L4029S2O0.box),((848,4030,6,0),P848L4030S6O0.box),((848,4031,3,0),P848L4031S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP848L3903S1O0 : source (848,3903,1,0) = some P848L3903S1O0.box := by decide +kernel
theorem sourceP848L3917S1O0 : source (848,3917,1,0) = some P848L3917S1O0.box := by decide +kernel
theorem sourceP848L3935S0O0 : source (848,3935,0,0) = some P848L3935S0O0.box := by decide +kernel
theorem sourceP848L3935S2O0 : source (848,3935,2,0) = some P848L3935S2O0.box := by decide +kernel
theorem sourceP848L3965S0O0 : source (848,3965,0,0) = some P848L3965S0O0.box := by decide +kernel
theorem sourceP848L3965S2O0 : source (848,3965,2,0) = some P848L3965S2O0.box := by decide +kernel
theorem sourceP848L3966S0O0 : source (848,3966,0,0) = some P848L3966S0O0.box := by decide +kernel
theorem sourceP848L3966S1O0 : source (848,3966,1,0) = some P848L3966S1O0.box := by decide +kernel
theorem sourceP848L3966S2O0 : source (848,3966,2,0) = some P848L3966S2O0.box := by decide +kernel
theorem sourceP848L3966S5O0 : source (848,3966,5,0) = some P848L3966S5O0.box := by decide +kernel
theorem sourceP848L3980S0O0 : source (848,3980,0,0) = some P848L3980S0O0.box := by decide +kernel
theorem sourceP848L3980S1O0 : source (848,3980,1,0) = some P848L3980S1O0.box := by decide +kernel
theorem sourceP848L4029S1O0 : source (848,4029,1,0) = some P848L4029S1O0.box := by decide +kernel
theorem sourceP848L4029S2O0 : source (848,4029,2,0) = some P848L4029S2O0.box := by decide +kernel
theorem sourceP848L4030S6O0 : source (848,4030,6,0) = some P848L4030S6O0.box := by decide +kernel
theorem sourceP848L4031S3O0 : source (848,4031,3,0) = some P848L4031S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (848,3903,1,0) ∨ k = (848,3917,1,0) ∨ k = (848,3935,0,0) ∨ k = (848,3935,2,0) ∨ k = (848,3965,0,0) ∨ k = (848,3965,2,0) ∨ k = (848,3966,0,0) ∨ k = (848,3966,1,0) ∨ k = (848,3966,2,0) ∨ k = (848,3966,5,0) ∨ k = (848,3980,0,0) ∨ k = (848,3980,1,0) ∨ k = (848,4029,1,0) ∨ k = (848,4029,2,0) ∨ k = (848,4030,6,0) ∨ k = (848,4031,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0848.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P848L3903S1O0.box = b := Option.some.inj (sourceP848L3903S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0013.rowP848L3903S1O0 p w inside
  · subst k
    have same : P848L3917S1O0.box = b := Option.some.inj (sourceP848L3917S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0013.rowP848L3917S1O0 p w inside
  · subst k
    have same : P848L3935S0O0.box = b := Option.some.inj (sourceP848L3935S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0013.rowP848L3935S0O0 p w inside
  · subst k
    have same : P848L3935S2O0.box = b := Option.some.inj (sourceP848L3935S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0013.rowP848L3935S2O0 p w inside
  · subst k
    have same : P848L3965S0O0.box = b := Option.some.inj (sourceP848L3965S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0013.rowP848L3965S0O0 p w inside
  · subst k
    have same : P848L3965S2O0.box = b := Option.some.inj (sourceP848L3965S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0013.rowP848L3965S2O0 p w inside
  · subst k
    have same : P848L3966S0O0.box = b := Option.some.inj (sourceP848L3966S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0013.rowP848L3966S0O0 p w inside
  · subst k
    have same : P848L3966S1O0.box = b := Option.some.inj (sourceP848L3966S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0013.rowP848L3966S1O0 p w inside
  · subst k
    have same : P848L3966S2O0.box = b := Option.some.inj (sourceP848L3966S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0013.rowP848L3966S2O0 p w inside
  · subst k
    have same : P848L3966S5O0.box = b := Option.some.inj (sourceP848L3966S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0013.rowP848L3966S5O0 p w inside
  · subst k
    have same : P848L3980S0O0.box = b := Option.some.inj (sourceP848L3980S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0013.rowP848L3980S0O0 p w inside
  · subst k
    have same : P848L3980S1O0.box = b := Option.some.inj (sourceP848L3980S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0013.rowP848L3980S1O0 p w inside
  · subst k
    have same : P848L4029S1O0.box = b := Option.some.inj (sourceP848L4029S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0013.rowP848L4029S1O0 p w inside
  · subst k
    have same : P848L4029S2O0.box = b := Option.some.inj (sourceP848L4029S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0013.rowP848L4029S2O0 p w inside
  · subst k
    have same : P848L4030S6O0.box = b := Option.some.inj (sourceP848L4030S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0013.rowP848L4030S6O0 p w inside
  · subst k
    have same : P848L4031S3O0.box = b := Option.some.inj (sourceP848L4031S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0013.rowP848L4031S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0013
