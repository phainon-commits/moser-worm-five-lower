import Cloud.Route.Crop.AppliedLinksPart0898Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((898,1216,17,0),P898L1216S17O0.box),((898,1216,18,0),P898L1216S18O0.box),((898,1216,20,0),P898L1216S20O0.box),((898,1216,22,0),P898L1216S22O0.box),((898,1223,0,0),P898L1223S0O0.box),((898,1231,0,0),P898L1231S0O0.box),((898,1231,1,0),P898L1231S1O0.box),((898,1231,2,0),P898L1231S2O0.box),((898,1231,3,0),P898L1231S3O0.box),((898,1231,4,0),P898L1231S4O0.box),((898,1231,5,0),P898L1231S5O0.box),((898,1234,0,0),P898L1234S0O0.box),((898,1333,0,0),P898L1333S0O0.box),((898,1333,1,0),P898L1333S1O0.box),((898,1333,3,0),P898L1333S3O0.box),((898,1333,4,0),P898L1333S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP898L1216S17O0 : source (898,1216,17,0) = some P898L1216S17O0.box := by decide +kernel
theorem sourceP898L1216S18O0 : source (898,1216,18,0) = some P898L1216S18O0.box := by decide +kernel
theorem sourceP898L1216S20O0 : source (898,1216,20,0) = some P898L1216S20O0.box := by decide +kernel
theorem sourceP898L1216S22O0 : source (898,1216,22,0) = some P898L1216S22O0.box := by decide +kernel
theorem sourceP898L1223S0O0 : source (898,1223,0,0) = some P898L1223S0O0.box := by decide +kernel
theorem sourceP898L1231S0O0 : source (898,1231,0,0) = some P898L1231S0O0.box := by decide +kernel
theorem sourceP898L1231S1O0 : source (898,1231,1,0) = some P898L1231S1O0.box := by decide +kernel
theorem sourceP898L1231S2O0 : source (898,1231,2,0) = some P898L1231S2O0.box := by decide +kernel
theorem sourceP898L1231S3O0 : source (898,1231,3,0) = some P898L1231S3O0.box := by decide +kernel
theorem sourceP898L1231S4O0 : source (898,1231,4,0) = some P898L1231S4O0.box := by decide +kernel
theorem sourceP898L1231S5O0 : source (898,1231,5,0) = some P898L1231S5O0.box := by decide +kernel
theorem sourceP898L1234S0O0 : source (898,1234,0,0) = some P898L1234S0O0.box := by decide +kernel
theorem sourceP898L1333S0O0 : source (898,1333,0,0) = some P898L1333S0O0.box := by decide +kernel
theorem sourceP898L1333S1O0 : source (898,1333,1,0) = some P898L1333S1O0.box := by decide +kernel
theorem sourceP898L1333S3O0 : source (898,1333,3,0) = some P898L1333S3O0.box := by decide +kernel
theorem sourceP898L1333S4O0 : source (898,1333,4,0) = some P898L1333S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (898,1216,17,0) ∨ k = (898,1216,18,0) ∨ k = (898,1216,20,0) ∨ k = (898,1216,22,0) ∨ k = (898,1223,0,0) ∨ k = (898,1231,0,0) ∨ k = (898,1231,1,0) ∨ k = (898,1231,2,0) ∨ k = (898,1231,3,0) ∨ k = (898,1231,4,0) ∨ k = (898,1231,5,0) ∨ k = (898,1234,0,0) ∨ k = (898,1333,0,0) ∨ k = (898,1333,1,0) ∨ k = (898,1333,3,0) ∨ k = (898,1333,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0898.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P898L1216S17O0.box = b := Option.some.inj (sourceP898L1216S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0004.rowP898L1216S17O0 p w inside
  · subst k
    have same : P898L1216S18O0.box = b := Option.some.inj (sourceP898L1216S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0004.rowP898L1216S18O0 p w inside
  · subst k
    have same : P898L1216S20O0.box = b := Option.some.inj (sourceP898L1216S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0004.rowP898L1216S20O0 p w inside
  · subst k
    have same : P898L1216S22O0.box = b := Option.some.inj (sourceP898L1216S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0004.rowP898L1216S22O0 p w inside
  · subst k
    have same : P898L1223S0O0.box = b := Option.some.inj (sourceP898L1223S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0004.rowP898L1223S0O0 p w inside
  · subst k
    have same : P898L1231S0O0.box = b := Option.some.inj (sourceP898L1231S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0004.rowP898L1231S0O0 p w inside
  · subst k
    have same : P898L1231S1O0.box = b := Option.some.inj (sourceP898L1231S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0004.rowP898L1231S1O0 p w inside
  · subst k
    have same : P898L1231S2O0.box = b := Option.some.inj (sourceP898L1231S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0004.rowP898L1231S2O0 p w inside
  · subst k
    have same : P898L1231S3O0.box = b := Option.some.inj (sourceP898L1231S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0004.rowP898L1231S3O0 p w inside
  · subst k
    have same : P898L1231S4O0.box = b := Option.some.inj (sourceP898L1231S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0004.rowP898L1231S4O0 p w inside
  · subst k
    have same : P898L1231S5O0.box = b := Option.some.inj (sourceP898L1231S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0004.rowP898L1231S5O0 p w inside
  · subst k
    have same : P898L1234S0O0.box = b := Option.some.inj (sourceP898L1234S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0004.rowP898L1234S0O0 p w inside
  · subst k
    have same : P898L1333S0O0.box = b := Option.some.inj (sourceP898L1333S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0004.rowP898L1333S0O0 p w inside
  · subst k
    have same : P898L1333S1O0.box = b := Option.some.inj (sourceP898L1333S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0004.rowP898L1333S1O0 p w inside
  · subst k
    have same : P898L1333S3O0.box = b := Option.some.inj (sourceP898L1333S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0004.rowP898L1333S3O0 p w inside
  · subst k
    have same : P898L1333S4O0.box = b := Option.some.inj (sourceP898L1333S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0004.rowP898L1333S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0004
