import Cloud.Route.Crop.AppliedLinksPart0643Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((643,405,0,0),P643L405S0O0.box),((643,405,1,0),P643L405S1O0.box),((643,606,0,0),P643L606S0O0.box),((643,606,1,0),P643L606S1O0.box),((643,606,2,0),P643L606S2O0.box),((643,606,3,0),P643L606S3O0.box),((643,606,4,0),P643L606S4O0.box),((643,606,5,0),P643L606S5O0.box),((643,606,6,0),P643L606S6O0.box),((643,606,7,0),P643L606S7O0.box),((643,606,8,0),P643L606S8O0.box),((643,2016,0,0),P643L2016S0O0.box),((643,2016,1,0),P643L2016S1O0.box),((643,2016,2,0),P643L2016S2O0.box),((643,2016,3,0),P643L2016S3O0.box),((643,2016,4,0),P643L2016S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP643L405S0O0 : source (643,405,0,0) = some P643L405S0O0.box := by decide +kernel
theorem sourceP643L405S1O0 : source (643,405,1,0) = some P643L405S1O0.box := by decide +kernel
theorem sourceP643L606S0O0 : source (643,606,0,0) = some P643L606S0O0.box := by decide +kernel
theorem sourceP643L606S1O0 : source (643,606,1,0) = some P643L606S1O0.box := by decide +kernel
theorem sourceP643L606S2O0 : source (643,606,2,0) = some P643L606S2O0.box := by decide +kernel
theorem sourceP643L606S3O0 : source (643,606,3,0) = some P643L606S3O0.box := by decide +kernel
theorem sourceP643L606S4O0 : source (643,606,4,0) = some P643L606S4O0.box := by decide +kernel
theorem sourceP643L606S5O0 : source (643,606,5,0) = some P643L606S5O0.box := by decide +kernel
theorem sourceP643L606S6O0 : source (643,606,6,0) = some P643L606S6O0.box := by decide +kernel
theorem sourceP643L606S7O0 : source (643,606,7,0) = some P643L606S7O0.box := by decide +kernel
theorem sourceP643L606S8O0 : source (643,606,8,0) = some P643L606S8O0.box := by decide +kernel
theorem sourceP643L2016S0O0 : source (643,2016,0,0) = some P643L2016S0O0.box := by decide +kernel
theorem sourceP643L2016S1O0 : source (643,2016,1,0) = some P643L2016S1O0.box := by decide +kernel
theorem sourceP643L2016S2O0 : source (643,2016,2,0) = some P643L2016S2O0.box := by decide +kernel
theorem sourceP643L2016S3O0 : source (643,2016,3,0) = some P643L2016S3O0.box := by decide +kernel
theorem sourceP643L2016S4O0 : source (643,2016,4,0) = some P643L2016S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (643,405,0,0) ∨ k = (643,405,1,0) ∨ k = (643,606,0,0) ∨ k = (643,606,1,0) ∨ k = (643,606,2,0) ∨ k = (643,606,3,0) ∨ k = (643,606,4,0) ∨ k = (643,606,5,0) ∨ k = (643,606,6,0) ∨ k = (643,606,7,0) ∨ k = (643,606,8,0) ∨ k = (643,2016,0,0) ∨ k = (643,2016,1,0) ∨ k = (643,2016,2,0) ∨ k = (643,2016,3,0) ∨ k = (643,2016,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0643.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P643L405S0O0.box = b := Option.some.inj (sourceP643L405S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0000.rowP643L405S0O0 p w inside
  · subst k
    have same : P643L405S1O0.box = b := Option.some.inj (sourceP643L405S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0000.rowP643L405S1O0 p w inside
  · subst k
    have same : P643L606S0O0.box = b := Option.some.inj (sourceP643L606S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0000.rowP643L606S0O0 p w inside
  · subst k
    have same : P643L606S1O0.box = b := Option.some.inj (sourceP643L606S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0000.rowP643L606S1O0 p w inside
  · subst k
    have same : P643L606S2O0.box = b := Option.some.inj (sourceP643L606S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0000.rowP643L606S2O0 p w inside
  · subst k
    have same : P643L606S3O0.box = b := Option.some.inj (sourceP643L606S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0000.rowP643L606S3O0 p w inside
  · subst k
    have same : P643L606S4O0.box = b := Option.some.inj (sourceP643L606S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0000.rowP643L606S4O0 p w inside
  · subst k
    have same : P643L606S5O0.box = b := Option.some.inj (sourceP643L606S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0000.rowP643L606S5O0 p w inside
  · subst k
    have same : P643L606S6O0.box = b := Option.some.inj (sourceP643L606S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0000.rowP643L606S6O0 p w inside
  · subst k
    have same : P643L606S7O0.box = b := Option.some.inj (sourceP643L606S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0000.rowP643L606S7O0 p w inside
  · subst k
    have same : P643L606S8O0.box = b := Option.some.inj (sourceP643L606S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0000.rowP643L606S8O0 p w inside
  · subst k
    have same : P643L2016S0O0.box = b := Option.some.inj (sourceP643L2016S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0000.rowP643L2016S0O0 p w inside
  · subst k
    have same : P643L2016S1O0.box = b := Option.some.inj (sourceP643L2016S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0000.rowP643L2016S1O0 p w inside
  · subst k
    have same : P643L2016S2O0.box = b := Option.some.inj (sourceP643L2016S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0000.rowP643L2016S2O0 p w inside
  · subst k
    have same : P643L2016S3O0.box = b := Option.some.inj (sourceP643L2016S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0000.rowP643L2016S3O0 p w inside
  · subst k
    have same : P643L2016S4O0.box = b := Option.some.inj (sourceP643L2016S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0000.rowP643L2016S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0000
