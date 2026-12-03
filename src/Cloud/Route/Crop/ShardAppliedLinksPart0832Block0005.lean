import Cloud.Route.Crop.AppliedLinksPart0832Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0832Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((832,4313,0,0),P832L4313S0O0.box),((832,4313,1,0),P832L4313S1O0.box),((832,4313,8,0),P832L4313S8O0.box),((832,4316,0,0),P832L4316S0O0.box),((832,4320,1,0),P832L4320S1O0.box),((832,4320,3,0),P832L4320S3O0.box),((832,4333,1,0),P832L4333S1O0.box),((832,4337,26,0),P832L4337S26O0.box),((832,4416,0,0),P832L4416S0O0.box),((832,4416,2,0),P832L4416S2O0.box),((832,4417,5,0),P832L4417S5O0.box),((832,4417,6,0),P832L4417S6O0.box),((832,4417,7,0),P832L4417S7O0.box),((832,4477,33,0),P832L4477S33O0.box),((832,4477,35,0),P832L4477S35O0.box),((832,4477,37,0),P832L4477S37O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP832L4313S0O0 : source (832,4313,0,0) = some P832L4313S0O0.box := by decide +kernel
theorem sourceP832L4313S1O0 : source (832,4313,1,0) = some P832L4313S1O0.box := by decide +kernel
theorem sourceP832L4313S8O0 : source (832,4313,8,0) = some P832L4313S8O0.box := by decide +kernel
theorem sourceP832L4316S0O0 : source (832,4316,0,0) = some P832L4316S0O0.box := by decide +kernel
theorem sourceP832L4320S1O0 : source (832,4320,1,0) = some P832L4320S1O0.box := by decide +kernel
theorem sourceP832L4320S3O0 : source (832,4320,3,0) = some P832L4320S3O0.box := by decide +kernel
theorem sourceP832L4333S1O0 : source (832,4333,1,0) = some P832L4333S1O0.box := by decide +kernel
theorem sourceP832L4337S26O0 : source (832,4337,26,0) = some P832L4337S26O0.box := by decide +kernel
theorem sourceP832L4416S0O0 : source (832,4416,0,0) = some P832L4416S0O0.box := by decide +kernel
theorem sourceP832L4416S2O0 : source (832,4416,2,0) = some P832L4416S2O0.box := by decide +kernel
theorem sourceP832L4417S5O0 : source (832,4417,5,0) = some P832L4417S5O0.box := by decide +kernel
theorem sourceP832L4417S6O0 : source (832,4417,6,0) = some P832L4417S6O0.box := by decide +kernel
theorem sourceP832L4417S7O0 : source (832,4417,7,0) = some P832L4417S7O0.box := by decide +kernel
theorem sourceP832L4477S33O0 : source (832,4477,33,0) = some P832L4477S33O0.box := by decide +kernel
theorem sourceP832L4477S35O0 : source (832,4477,35,0) = some P832L4477S35O0.box := by decide +kernel
theorem sourceP832L4477S37O0 : source (832,4477,37,0) = some P832L4477S37O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (832,4313,0,0) ∨ k = (832,4313,1,0) ∨ k = (832,4313,8,0) ∨ k = (832,4316,0,0) ∨ k = (832,4320,1,0) ∨ k = (832,4320,3,0) ∨ k = (832,4333,1,0) ∨ k = (832,4337,26,0) ∨ k = (832,4416,0,0) ∨ k = (832,4416,2,0) ∨ k = (832,4417,5,0) ∨ k = (832,4417,6,0) ∨ k = (832,4417,7,0) ∨ k = (832,4477,33,0) ∨ k = (832,4477,35,0) ∨ k = (832,4477,37,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0832.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P832L4313S0O0.box = b := Option.some.inj (sourceP832L4313S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0005.rowP832L4313S0O0 p w inside
  · subst k
    have same : P832L4313S1O0.box = b := Option.some.inj (sourceP832L4313S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0005.rowP832L4313S1O0 p w inside
  · subst k
    have same : P832L4313S8O0.box = b := Option.some.inj (sourceP832L4313S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0005.rowP832L4313S8O0 p w inside
  · subst k
    have same : P832L4316S0O0.box = b := Option.some.inj (sourceP832L4316S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0005.rowP832L4316S0O0 p w inside
  · subst k
    have same : P832L4320S1O0.box = b := Option.some.inj (sourceP832L4320S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0005.rowP832L4320S1O0 p w inside
  · subst k
    have same : P832L4320S3O0.box = b := Option.some.inj (sourceP832L4320S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0005.rowP832L4320S3O0 p w inside
  · subst k
    have same : P832L4333S1O0.box = b := Option.some.inj (sourceP832L4333S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0005.rowP832L4333S1O0 p w inside
  · subst k
    have same : P832L4337S26O0.box = b := Option.some.inj (sourceP832L4337S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0005.rowP832L4337S26O0 p w inside
  · subst k
    have same : P832L4416S0O0.box = b := Option.some.inj (sourceP832L4416S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0005.rowP832L4416S0O0 p w inside
  · subst k
    have same : P832L4416S2O0.box = b := Option.some.inj (sourceP832L4416S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0005.rowP832L4416S2O0 p w inside
  · subst k
    have same : P832L4417S5O0.box = b := Option.some.inj (sourceP832L4417S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0005.rowP832L4417S5O0 p w inside
  · subst k
    have same : P832L4417S6O0.box = b := Option.some.inj (sourceP832L4417S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0005.rowP832L4417S6O0 p w inside
  · subst k
    have same : P832L4417S7O0.box = b := Option.some.inj (sourceP832L4417S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0005.rowP832L4417S7O0 p w inside
  · subst k
    have same : P832L4477S33O0.box = b := Option.some.inj (sourceP832L4477S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0005.rowP832L4477S33O0 p w inside
  · subst k
    have same : P832L4477S35O0.box = b := Option.some.inj (sourceP832L4477S35O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0005.rowP832L4477S35O0 p w inside
  · subst k
    have same : P832L4477S37O0.box = b := Option.some.inj (sourceP832L4477S37O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0005.rowP832L4477S37O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0832Block0005
