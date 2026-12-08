import Cloud.Route.Crop.AppliedLinksPart0515Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((515,1146,6,0),P515L1146S6O0.box),((515,1146,7,0),P515L1146S7O0.box),((515,1146,8,0),P515L1146S8O0.box),((515,1146,9,0),P515L1146S9O0.box),((515,1146,10,0),P515L1146S10O0.box),((515,1146,11,0),P515L1146S11O0.box),((515,1146,12,0),P515L1146S12O0.box),((515,1151,0,0),P515L1151S0O0.box),((515,1151,2,0),P515L1151S2O0.box),((515,1159,4,0),P515L1159S4O0.box),((515,1162,2,0),P515L1162S2O0.box),((515,1170,1,0),P515L1170S1O0.box),((515,1171,0,0),P515L1171S0O0.box),((515,1181,3,0),P515L1181S3O0.box),((515,1181,6,0),P515L1181S6O0.box),((515,1227,0,0),P515L1227S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP515L1146S6O0 : source (515,1146,6,0) = some P515L1146S6O0.box := by decide +kernel
theorem sourceP515L1146S7O0 : source (515,1146,7,0) = some P515L1146S7O0.box := by decide +kernel
theorem sourceP515L1146S8O0 : source (515,1146,8,0) = some P515L1146S8O0.box := by decide +kernel
theorem sourceP515L1146S9O0 : source (515,1146,9,0) = some P515L1146S9O0.box := by decide +kernel
theorem sourceP515L1146S10O0 : source (515,1146,10,0) = some P515L1146S10O0.box := by decide +kernel
theorem sourceP515L1146S11O0 : source (515,1146,11,0) = some P515L1146S11O0.box := by decide +kernel
theorem sourceP515L1146S12O0 : source (515,1146,12,0) = some P515L1146S12O0.box := by decide +kernel
theorem sourceP515L1151S0O0 : source (515,1151,0,0) = some P515L1151S0O0.box := by decide +kernel
theorem sourceP515L1151S2O0 : source (515,1151,2,0) = some P515L1151S2O0.box := by decide +kernel
theorem sourceP515L1159S4O0 : source (515,1159,4,0) = some P515L1159S4O0.box := by decide +kernel
theorem sourceP515L1162S2O0 : source (515,1162,2,0) = some P515L1162S2O0.box := by decide +kernel
theorem sourceP515L1170S1O0 : source (515,1170,1,0) = some P515L1170S1O0.box := by decide +kernel
theorem sourceP515L1171S0O0 : source (515,1171,0,0) = some P515L1171S0O0.box := by decide +kernel
theorem sourceP515L1181S3O0 : source (515,1181,3,0) = some P515L1181S3O0.box := by decide +kernel
theorem sourceP515L1181S6O0 : source (515,1181,6,0) = some P515L1181S6O0.box := by decide +kernel
theorem sourceP515L1227S0O0 : source (515,1227,0,0) = some P515L1227S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (515,1146,6,0) ∨ k = (515,1146,7,0) ∨ k = (515,1146,8,0) ∨ k = (515,1146,9,0) ∨ k = (515,1146,10,0) ∨ k = (515,1146,11,0) ∨ k = (515,1146,12,0) ∨ k = (515,1151,0,0) ∨ k = (515,1151,2,0) ∨ k = (515,1159,4,0) ∨ k = (515,1162,2,0) ∨ k = (515,1170,1,0) ∨ k = (515,1171,0,0) ∨ k = (515,1181,3,0) ∨ k = (515,1181,6,0) ∨ k = (515,1227,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0515.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P515L1146S6O0.box = b := Option.some.inj (sourceP515L1146S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0004.rowP515L1146S6O0 p w inside
  · subst k
    have same : P515L1146S7O0.box = b := Option.some.inj (sourceP515L1146S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0004.rowP515L1146S7O0 p w inside
  · subst k
    have same : P515L1146S8O0.box = b := Option.some.inj (sourceP515L1146S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0004.rowP515L1146S8O0 p w inside
  · subst k
    have same : P515L1146S9O0.box = b := Option.some.inj (sourceP515L1146S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0004.rowP515L1146S9O0 p w inside
  · subst k
    have same : P515L1146S10O0.box = b := Option.some.inj (sourceP515L1146S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0004.rowP515L1146S10O0 p w inside
  · subst k
    have same : P515L1146S11O0.box = b := Option.some.inj (sourceP515L1146S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0004.rowP515L1146S11O0 p w inside
  · subst k
    have same : P515L1146S12O0.box = b := Option.some.inj (sourceP515L1146S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0004.rowP515L1146S12O0 p w inside
  · subst k
    have same : P515L1151S0O0.box = b := Option.some.inj (sourceP515L1151S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0004.rowP515L1151S0O0 p w inside
  · subst k
    have same : P515L1151S2O0.box = b := Option.some.inj (sourceP515L1151S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0004.rowP515L1151S2O0 p w inside
  · subst k
    have same : P515L1159S4O0.box = b := Option.some.inj (sourceP515L1159S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0004.rowP515L1159S4O0 p w inside
  · subst k
    have same : P515L1162S2O0.box = b := Option.some.inj (sourceP515L1162S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0004.rowP515L1162S2O0 p w inside
  · subst k
    have same : P515L1170S1O0.box = b := Option.some.inj (sourceP515L1170S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0004.rowP515L1170S1O0 p w inside
  · subst k
    have same : P515L1171S0O0.box = b := Option.some.inj (sourceP515L1171S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0004.rowP515L1171S0O0 p w inside
  · subst k
    have same : P515L1181S3O0.box = b := Option.some.inj (sourceP515L1181S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0004.rowP515L1181S3O0 p w inside
  · subst k
    have same : P515L1181S6O0.box = b := Option.some.inj (sourceP515L1181S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0004.rowP515L1181S6O0 p w inside
  · subst k
    have same : P515L1227S0O0.box = b := Option.some.inj (sourceP515L1227S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0004.rowP515L1227S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0004
