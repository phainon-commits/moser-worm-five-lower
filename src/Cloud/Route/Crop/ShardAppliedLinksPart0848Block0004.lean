import Cloud.Route.Crop.AppliedLinksPart0848Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((848,1076,6,0),P848L1076S6O0.box),((848,1079,3,0),P848L1079S3O0.box),((848,1081,1,0),P848L1081S1O0.box),((848,1083,3,0),P848L1083S3O0.box),((848,1083,4,0),P848L1083S4O0.box),((848,1107,1,0),P848L1107S1O0.box),((848,1107,2,0),P848L1107S2O0.box),((848,1181,1,0),P848L1181S1O0.box),((848,1200,0,0),P848L1200S0O0.box),((848,1201,0,0),P848L1201S0O0.box),((848,1205,2,0),P848L1205S2O0.box),((848,1205,4,0),P848L1205S4O0.box),((848,1208,2,0),P848L1208S2O0.box),((848,1247,0,0),P848L1247S0O0.box),((848,1271,1,0),P848L1271S1O0.box),((848,1276,1,0),P848L1276S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP848L1076S6O0 : source (848,1076,6,0) = some P848L1076S6O0.box := by decide +kernel
theorem sourceP848L1079S3O0 : source (848,1079,3,0) = some P848L1079S3O0.box := by decide +kernel
theorem sourceP848L1081S1O0 : source (848,1081,1,0) = some P848L1081S1O0.box := by decide +kernel
theorem sourceP848L1083S3O0 : source (848,1083,3,0) = some P848L1083S3O0.box := by decide +kernel
theorem sourceP848L1083S4O0 : source (848,1083,4,0) = some P848L1083S4O0.box := by decide +kernel
theorem sourceP848L1107S1O0 : source (848,1107,1,0) = some P848L1107S1O0.box := by decide +kernel
theorem sourceP848L1107S2O0 : source (848,1107,2,0) = some P848L1107S2O0.box := by decide +kernel
theorem sourceP848L1181S1O0 : source (848,1181,1,0) = some P848L1181S1O0.box := by decide +kernel
theorem sourceP848L1200S0O0 : source (848,1200,0,0) = some P848L1200S0O0.box := by decide +kernel
theorem sourceP848L1201S0O0 : source (848,1201,0,0) = some P848L1201S0O0.box := by decide +kernel
theorem sourceP848L1205S2O0 : source (848,1205,2,0) = some P848L1205S2O0.box := by decide +kernel
theorem sourceP848L1205S4O0 : source (848,1205,4,0) = some P848L1205S4O0.box := by decide +kernel
theorem sourceP848L1208S2O0 : source (848,1208,2,0) = some P848L1208S2O0.box := by decide +kernel
theorem sourceP848L1247S0O0 : source (848,1247,0,0) = some P848L1247S0O0.box := by decide +kernel
theorem sourceP848L1271S1O0 : source (848,1271,1,0) = some P848L1271S1O0.box := by decide +kernel
theorem sourceP848L1276S1O0 : source (848,1276,1,0) = some P848L1276S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (848,1076,6,0) ∨ k = (848,1079,3,0) ∨ k = (848,1081,1,0) ∨ k = (848,1083,3,0) ∨ k = (848,1083,4,0) ∨ k = (848,1107,1,0) ∨ k = (848,1107,2,0) ∨ k = (848,1181,1,0) ∨ k = (848,1200,0,0) ∨ k = (848,1201,0,0) ∨ k = (848,1205,2,0) ∨ k = (848,1205,4,0) ∨ k = (848,1208,2,0) ∨ k = (848,1247,0,0) ∨ k = (848,1271,1,0) ∨ k = (848,1276,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0848.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P848L1076S6O0.box = b := Option.some.inj (sourceP848L1076S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0004.rowP848L1076S6O0 p w inside
  · subst k
    have same : P848L1079S3O0.box = b := Option.some.inj (sourceP848L1079S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0004.rowP848L1079S3O0 p w inside
  · subst k
    have same : P848L1081S1O0.box = b := Option.some.inj (sourceP848L1081S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0004.rowP848L1081S1O0 p w inside
  · subst k
    have same : P848L1083S3O0.box = b := Option.some.inj (sourceP848L1083S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0004.rowP848L1083S3O0 p w inside
  · subst k
    have same : P848L1083S4O0.box = b := Option.some.inj (sourceP848L1083S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0004.rowP848L1083S4O0 p w inside
  · subst k
    have same : P848L1107S1O0.box = b := Option.some.inj (sourceP848L1107S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0004.rowP848L1107S1O0 p w inside
  · subst k
    have same : P848L1107S2O0.box = b := Option.some.inj (sourceP848L1107S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0004.rowP848L1107S2O0 p w inside
  · subst k
    have same : P848L1181S1O0.box = b := Option.some.inj (sourceP848L1181S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0004.rowP848L1181S1O0 p w inside
  · subst k
    have same : P848L1200S0O0.box = b := Option.some.inj (sourceP848L1200S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0004.rowP848L1200S0O0 p w inside
  · subst k
    have same : P848L1201S0O0.box = b := Option.some.inj (sourceP848L1201S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0004.rowP848L1201S0O0 p w inside
  · subst k
    have same : P848L1205S2O0.box = b := Option.some.inj (sourceP848L1205S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0004.rowP848L1205S2O0 p w inside
  · subst k
    have same : P848L1205S4O0.box = b := Option.some.inj (sourceP848L1205S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0004.rowP848L1205S4O0 p w inside
  · subst k
    have same : P848L1208S2O0.box = b := Option.some.inj (sourceP848L1208S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0004.rowP848L1208S2O0 p w inside
  · subst k
    have same : P848L1247S0O0.box = b := Option.some.inj (sourceP848L1247S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0004.rowP848L1247S0O0 p w inside
  · subst k
    have same : P848L1271S1O0.box = b := Option.some.inj (sourceP848L1271S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0004.rowP848L1271S1O0 p w inside
  · subst k
    have same : P848L1276S1O0.box = b := Option.some.inj (sourceP848L1276S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0004.rowP848L1276S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0004
