import Cloud.Route.Crop.AppliedLinksPart0350Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0350Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((350,67,5,0),P350L67S5O0.box),((350,67,6,0),P350L67S6O0.box),((350,67,9,0),P350L67S9O0.box),((350,82,1,0),P350L82S1O0.box),((350,406,0,0),P350L406S0O0.box),((350,406,1,0),P350L406S1O0.box),((350,407,0,0),P350L407S0O0.box),((350,440,0,0),P350L440S0O0.box),((350,441,0,0),P350L441S0O0.box),((350,518,3,0),P350L518S3O0.box),((350,518,8,0),P350L518S8O0.box),((350,518,9,0),P350L518S9O0.box),((350,657,11,0),P350L657S11O0.box),((350,657,23,0),P350L657S23O0.box),((350,667,10,0),P350L667S10O0.box),((350,671,2,0),P350L671S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP350L67S5O0 : source (350,67,5,0) = some P350L67S5O0.box := by decide +kernel
theorem sourceP350L67S6O0 : source (350,67,6,0) = some P350L67S6O0.box := by decide +kernel
theorem sourceP350L67S9O0 : source (350,67,9,0) = some P350L67S9O0.box := by decide +kernel
theorem sourceP350L82S1O0 : source (350,82,1,0) = some P350L82S1O0.box := by decide +kernel
theorem sourceP350L406S0O0 : source (350,406,0,0) = some P350L406S0O0.box := by decide +kernel
theorem sourceP350L406S1O0 : source (350,406,1,0) = some P350L406S1O0.box := by decide +kernel
theorem sourceP350L407S0O0 : source (350,407,0,0) = some P350L407S0O0.box := by decide +kernel
theorem sourceP350L440S0O0 : source (350,440,0,0) = some P350L440S0O0.box := by decide +kernel
theorem sourceP350L441S0O0 : source (350,441,0,0) = some P350L441S0O0.box := by decide +kernel
theorem sourceP350L518S3O0 : source (350,518,3,0) = some P350L518S3O0.box := by decide +kernel
theorem sourceP350L518S8O0 : source (350,518,8,0) = some P350L518S8O0.box := by decide +kernel
theorem sourceP350L518S9O0 : source (350,518,9,0) = some P350L518S9O0.box := by decide +kernel
theorem sourceP350L657S11O0 : source (350,657,11,0) = some P350L657S11O0.box := by decide +kernel
theorem sourceP350L657S23O0 : source (350,657,23,0) = some P350L657S23O0.box := by decide +kernel
theorem sourceP350L667S10O0 : source (350,667,10,0) = some P350L667S10O0.box := by decide +kernel
theorem sourceP350L671S2O0 : source (350,671,2,0) = some P350L671S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (350,67,5,0) ∨ k = (350,67,6,0) ∨ k = (350,67,9,0) ∨ k = (350,82,1,0) ∨ k = (350,406,0,0) ∨ k = (350,406,1,0) ∨ k = (350,407,0,0) ∨ k = (350,440,0,0) ∨ k = (350,441,0,0) ∨ k = (350,518,3,0) ∨ k = (350,518,8,0) ∨ k = (350,518,9,0) ∨ k = (350,657,11,0) ∨ k = (350,657,23,0) ∨ k = (350,667,10,0) ∨ k = (350,671,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0350.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P350L67S5O0.box = b := Option.some.inj (sourceP350L67S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0000.rowP350L67S5O0 p w inside
  · subst k
    have same : P350L67S6O0.box = b := Option.some.inj (sourceP350L67S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0000.rowP350L67S6O0 p w inside
  · subst k
    have same : P350L67S9O0.box = b := Option.some.inj (sourceP350L67S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0000.rowP350L67S9O0 p w inside
  · subst k
    have same : P350L82S1O0.box = b := Option.some.inj (sourceP350L82S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0000.rowP350L82S1O0 p w inside
  · subst k
    have same : P350L406S0O0.box = b := Option.some.inj (sourceP350L406S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0000.rowP350L406S0O0 p w inside
  · subst k
    have same : P350L406S1O0.box = b := Option.some.inj (sourceP350L406S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0000.rowP350L406S1O0 p w inside
  · subst k
    have same : P350L407S0O0.box = b := Option.some.inj (sourceP350L407S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0000.rowP350L407S0O0 p w inside
  · subst k
    have same : P350L440S0O0.box = b := Option.some.inj (sourceP350L440S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0000.rowP350L440S0O0 p w inside
  · subst k
    have same : P350L441S0O0.box = b := Option.some.inj (sourceP350L441S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0000.rowP350L441S0O0 p w inside
  · subst k
    have same : P350L518S3O0.box = b := Option.some.inj (sourceP350L518S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0000.rowP350L518S3O0 p w inside
  · subst k
    have same : P350L518S8O0.box = b := Option.some.inj (sourceP350L518S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0000.rowP350L518S8O0 p w inside
  · subst k
    have same : P350L518S9O0.box = b := Option.some.inj (sourceP350L518S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0000.rowP350L518S9O0 p w inside
  · subst k
    have same : P350L657S11O0.box = b := Option.some.inj (sourceP350L657S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0000.rowP350L657S11O0 p w inside
  · subst k
    have same : P350L657S23O0.box = b := Option.some.inj (sourceP350L657S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0000.rowP350L657S23O0 p w inside
  · subst k
    have same : P350L667S10O0.box = b := Option.some.inj (sourceP350L667S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0000.rowP350L667S10O0 p w inside
  · subst k
    have same : P350L671S2O0.box = b := Option.some.inj (sourceP350L671S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0350Block0000.rowP350L671S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0350Block0000
