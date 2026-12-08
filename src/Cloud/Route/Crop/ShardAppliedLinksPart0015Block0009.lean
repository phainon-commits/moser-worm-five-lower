import Cloud.Route.Crop.AppliedLinksPart0015Block0009
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0015Block0009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((15,4229,0,0),P15L4229S0O0.box),((15,4231,0,0),P15L4231S0O0.box),((15,4231,2,0),P15L4231S2O0.box),((15,4231,3,0),P15L4231S3O0.box),((15,4231,4,0),P15L4231S4O0.box),((15,4231,7,0),P15L4231S7O0.box),((15,4231,8,0),P15L4231S8O0.box),((15,4231,9,0),P15L4231S9O0.box),((15,4231,10,0),P15L4231S10O0.box),((15,4231,11,0),P15L4231S11O0.box),((15,4231,16,0),P15L4231S16O0.box),((15,4231,17,0),P15L4231S17O0.box),((15,4231,18,0),P15L4231S18O0.box),((15,4231,19,0),P15L4231S19O0.box),((15,4231,21,0),P15L4231S21O0.box),((15,4231,22,0),P15L4231S22O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP15L4229S0O0 : source (15,4229,0,0) = some P15L4229S0O0.box := by decide +kernel
theorem sourceP15L4231S0O0 : source (15,4231,0,0) = some P15L4231S0O0.box := by decide +kernel
theorem sourceP15L4231S2O0 : source (15,4231,2,0) = some P15L4231S2O0.box := by decide +kernel
theorem sourceP15L4231S3O0 : source (15,4231,3,0) = some P15L4231S3O0.box := by decide +kernel
theorem sourceP15L4231S4O0 : source (15,4231,4,0) = some P15L4231S4O0.box := by decide +kernel
theorem sourceP15L4231S7O0 : source (15,4231,7,0) = some P15L4231S7O0.box := by decide +kernel
theorem sourceP15L4231S8O0 : source (15,4231,8,0) = some P15L4231S8O0.box := by decide +kernel
theorem sourceP15L4231S9O0 : source (15,4231,9,0) = some P15L4231S9O0.box := by decide +kernel
theorem sourceP15L4231S10O0 : source (15,4231,10,0) = some P15L4231S10O0.box := by decide +kernel
theorem sourceP15L4231S11O0 : source (15,4231,11,0) = some P15L4231S11O0.box := by decide +kernel
theorem sourceP15L4231S16O0 : source (15,4231,16,0) = some P15L4231S16O0.box := by decide +kernel
theorem sourceP15L4231S17O0 : source (15,4231,17,0) = some P15L4231S17O0.box := by decide +kernel
theorem sourceP15L4231S18O0 : source (15,4231,18,0) = some P15L4231S18O0.box := by decide +kernel
theorem sourceP15L4231S19O0 : source (15,4231,19,0) = some P15L4231S19O0.box := by decide +kernel
theorem sourceP15L4231S21O0 : source (15,4231,21,0) = some P15L4231S21O0.box := by decide +kernel
theorem sourceP15L4231S22O0 : source (15,4231,22,0) = some P15L4231S22O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (15,4229,0,0) ∨ k = (15,4231,0,0) ∨ k = (15,4231,2,0) ∨ k = (15,4231,3,0) ∨ k = (15,4231,4,0) ∨ k = (15,4231,7,0) ∨ k = (15,4231,8,0) ∨ k = (15,4231,9,0) ∨ k = (15,4231,10,0) ∨ k = (15,4231,11,0) ∨ k = (15,4231,16,0) ∨ k = (15,4231,17,0) ∨ k = (15,4231,18,0) ∨ k = (15,4231,19,0) ∨ k = (15,4231,21,0) ∨ k = (15,4231,22,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0015.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P15L4229S0O0.box = b := Option.some.inj (sourceP15L4229S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0009.rowP15L4229S0O0 p w inside
  · subst k
    have same : P15L4231S0O0.box = b := Option.some.inj (sourceP15L4231S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0009.rowP15L4231S0O0 p w inside
  · subst k
    have same : P15L4231S2O0.box = b := Option.some.inj (sourceP15L4231S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0009.rowP15L4231S2O0 p w inside
  · subst k
    have same : P15L4231S3O0.box = b := Option.some.inj (sourceP15L4231S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0009.rowP15L4231S3O0 p w inside
  · subst k
    have same : P15L4231S4O0.box = b := Option.some.inj (sourceP15L4231S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0009.rowP15L4231S4O0 p w inside
  · subst k
    have same : P15L4231S7O0.box = b := Option.some.inj (sourceP15L4231S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0009.rowP15L4231S7O0 p w inside
  · subst k
    have same : P15L4231S8O0.box = b := Option.some.inj (sourceP15L4231S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0009.rowP15L4231S8O0 p w inside
  · subst k
    have same : P15L4231S9O0.box = b := Option.some.inj (sourceP15L4231S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0009.rowP15L4231S9O0 p w inside
  · subst k
    have same : P15L4231S10O0.box = b := Option.some.inj (sourceP15L4231S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0009.rowP15L4231S10O0 p w inside
  · subst k
    have same : P15L4231S11O0.box = b := Option.some.inj (sourceP15L4231S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0009.rowP15L4231S11O0 p w inside
  · subst k
    have same : P15L4231S16O0.box = b := Option.some.inj (sourceP15L4231S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0009.rowP15L4231S16O0 p w inside
  · subst k
    have same : P15L4231S17O0.box = b := Option.some.inj (sourceP15L4231S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0009.rowP15L4231S17O0 p w inside
  · subst k
    have same : P15L4231S18O0.box = b := Option.some.inj (sourceP15L4231S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0009.rowP15L4231S18O0 p w inside
  · subst k
    have same : P15L4231S19O0.box = b := Option.some.inj (sourceP15L4231S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0009.rowP15L4231S19O0 p w inside
  · subst k
    have same : P15L4231S21O0.box = b := Option.some.inj (sourceP15L4231S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0009.rowP15L4231S21O0 p w inside
  · subst k
    have same : P15L4231S22O0.box = b := Option.some.inj (sourceP15L4231S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0009.rowP15L4231S22O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0015Block0009
