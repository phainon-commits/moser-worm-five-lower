import Cloud.Route.Crop.AppliedLinksPart0015Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0015Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((15,1106,16,0),P15L1106S16O0.box),((15,1106,17,0),P15L1106S17O0.box),((15,1106,18,0),P15L1106S18O0.box),((15,1106,20,0),P15L1106S20O0.box),((15,1106,21,0),P15L1106S21O0.box),((15,1106,22,0),P15L1106S22O0.box),((15,1106,23,0),P15L1106S23O0.box),((15,2006,0,0),P15L2006S0O0.box),((15,2053,3,0),P15L2053S3O0.box),((15,2053,4,0),P15L2053S4O0.box),((15,2053,5,0),P15L2053S5O0.box),((15,2393,2,0),P15L2393S2O0.box),((15,2393,4,0),P15L2393S4O0.box),((15,2393,9,0),P15L2393S9O0.box),((15,2393,10,0),P15L2393S10O0.box),((15,2401,0,0),P15L2401S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP15L1106S16O0 : source (15,1106,16,0) = some P15L1106S16O0.box := by decide +kernel
theorem sourceP15L1106S17O0 : source (15,1106,17,0) = some P15L1106S17O0.box := by decide +kernel
theorem sourceP15L1106S18O0 : source (15,1106,18,0) = some P15L1106S18O0.box := by decide +kernel
theorem sourceP15L1106S20O0 : source (15,1106,20,0) = some P15L1106S20O0.box := by decide +kernel
theorem sourceP15L1106S21O0 : source (15,1106,21,0) = some P15L1106S21O0.box := by decide +kernel
theorem sourceP15L1106S22O0 : source (15,1106,22,0) = some P15L1106S22O0.box := by decide +kernel
theorem sourceP15L1106S23O0 : source (15,1106,23,0) = some P15L1106S23O0.box := by decide +kernel
theorem sourceP15L2006S0O0 : source (15,2006,0,0) = some P15L2006S0O0.box := by decide +kernel
theorem sourceP15L2053S3O0 : source (15,2053,3,0) = some P15L2053S3O0.box := by decide +kernel
theorem sourceP15L2053S4O0 : source (15,2053,4,0) = some P15L2053S4O0.box := by decide +kernel
theorem sourceP15L2053S5O0 : source (15,2053,5,0) = some P15L2053S5O0.box := by decide +kernel
theorem sourceP15L2393S2O0 : source (15,2393,2,0) = some P15L2393S2O0.box := by decide +kernel
theorem sourceP15L2393S4O0 : source (15,2393,4,0) = some P15L2393S4O0.box := by decide +kernel
theorem sourceP15L2393S9O0 : source (15,2393,9,0) = some P15L2393S9O0.box := by decide +kernel
theorem sourceP15L2393S10O0 : source (15,2393,10,0) = some P15L2393S10O0.box := by decide +kernel
theorem sourceP15L2401S0O0 : source (15,2401,0,0) = some P15L2401S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (15,1106,16,0) ∨ k = (15,1106,17,0) ∨ k = (15,1106,18,0) ∨ k = (15,1106,20,0) ∨ k = (15,1106,21,0) ∨ k = (15,1106,22,0) ∨ k = (15,1106,23,0) ∨ k = (15,2006,0,0) ∨ k = (15,2053,3,0) ∨ k = (15,2053,4,0) ∨ k = (15,2053,5,0) ∨ k = (15,2393,2,0) ∨ k = (15,2393,4,0) ∨ k = (15,2393,9,0) ∨ k = (15,2393,10,0) ∨ k = (15,2401,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0015.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P15L1106S16O0.box = b := Option.some.inj (sourceP15L1106S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0004.rowP15L1106S16O0 p w inside
  · subst k
    have same : P15L1106S17O0.box = b := Option.some.inj (sourceP15L1106S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0004.rowP15L1106S17O0 p w inside
  · subst k
    have same : P15L1106S18O0.box = b := Option.some.inj (sourceP15L1106S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0004.rowP15L1106S18O0 p w inside
  · subst k
    have same : P15L1106S20O0.box = b := Option.some.inj (sourceP15L1106S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0004.rowP15L1106S20O0 p w inside
  · subst k
    have same : P15L1106S21O0.box = b := Option.some.inj (sourceP15L1106S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0004.rowP15L1106S21O0 p w inside
  · subst k
    have same : P15L1106S22O0.box = b := Option.some.inj (sourceP15L1106S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0004.rowP15L1106S22O0 p w inside
  · subst k
    have same : P15L1106S23O0.box = b := Option.some.inj (sourceP15L1106S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0004.rowP15L1106S23O0 p w inside
  · subst k
    have same : P15L2006S0O0.box = b := Option.some.inj (sourceP15L2006S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0004.rowP15L2006S0O0 p w inside
  · subst k
    have same : P15L2053S3O0.box = b := Option.some.inj (sourceP15L2053S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0004.rowP15L2053S3O0 p w inside
  · subst k
    have same : P15L2053S4O0.box = b := Option.some.inj (sourceP15L2053S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0004.rowP15L2053S4O0 p w inside
  · subst k
    have same : P15L2053S5O0.box = b := Option.some.inj (sourceP15L2053S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0004.rowP15L2053S5O0 p w inside
  · subst k
    have same : P15L2393S2O0.box = b := Option.some.inj (sourceP15L2393S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0004.rowP15L2393S2O0 p w inside
  · subst k
    have same : P15L2393S4O0.box = b := Option.some.inj (sourceP15L2393S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0004.rowP15L2393S4O0 p w inside
  · subst k
    have same : P15L2393S9O0.box = b := Option.some.inj (sourceP15L2393S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0004.rowP15L2393S9O0 p w inside
  · subst k
    have same : P15L2393S10O0.box = b := Option.some.inj (sourceP15L2393S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0004.rowP15L2393S10O0 p w inside
  · subst k
    have same : P15L2401S0O0.box = b := Option.some.inj (sourceP15L2401S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0004.rowP15L2401S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0015Block0004
