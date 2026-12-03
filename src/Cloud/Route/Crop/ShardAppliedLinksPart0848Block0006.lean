import Cloud.Route.Crop.AppliedLinksPart0848Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((848,1467,0,0),P848L1467S0O0.box),((848,1539,3,0),P848L1539S3O0.box),((848,1542,1,0),P848L1542S1O0.box),((848,1542,2,0),P848L1542S2O0.box),((848,1545,3,0),P848L1545S3O0.box),((848,1566,1,0),P848L1566S1O0.box),((848,1581,1,0),P848L1581S1O0.box),((848,1589,1,0),P848L1589S1O0.box),((848,1589,2,0),P848L1589S2O0.box),((848,1589,6,0),P848L1589S6O0.box),((848,1589,7,0),P848L1589S7O0.box),((848,1653,1,0),P848L1653S1O0.box),((848,1654,0,0),P848L1654S0O0.box),((848,1669,0,0),P848L1669S0O0.box),((848,1691,1,0),P848L1691S1O0.box),((848,1698,2,0),P848L1698S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP848L1467S0O0 : source (848,1467,0,0) = some P848L1467S0O0.box := by decide +kernel
theorem sourceP848L1539S3O0 : source (848,1539,3,0) = some P848L1539S3O0.box := by decide +kernel
theorem sourceP848L1542S1O0 : source (848,1542,1,0) = some P848L1542S1O0.box := by decide +kernel
theorem sourceP848L1542S2O0 : source (848,1542,2,0) = some P848L1542S2O0.box := by decide +kernel
theorem sourceP848L1545S3O0 : source (848,1545,3,0) = some P848L1545S3O0.box := by decide +kernel
theorem sourceP848L1566S1O0 : source (848,1566,1,0) = some P848L1566S1O0.box := by decide +kernel
theorem sourceP848L1581S1O0 : source (848,1581,1,0) = some P848L1581S1O0.box := by decide +kernel
theorem sourceP848L1589S1O0 : source (848,1589,1,0) = some P848L1589S1O0.box := by decide +kernel
theorem sourceP848L1589S2O0 : source (848,1589,2,0) = some P848L1589S2O0.box := by decide +kernel
theorem sourceP848L1589S6O0 : source (848,1589,6,0) = some P848L1589S6O0.box := by decide +kernel
theorem sourceP848L1589S7O0 : source (848,1589,7,0) = some P848L1589S7O0.box := by decide +kernel
theorem sourceP848L1653S1O0 : source (848,1653,1,0) = some P848L1653S1O0.box := by decide +kernel
theorem sourceP848L1654S0O0 : source (848,1654,0,0) = some P848L1654S0O0.box := by decide +kernel
theorem sourceP848L1669S0O0 : source (848,1669,0,0) = some P848L1669S0O0.box := by decide +kernel
theorem sourceP848L1691S1O0 : source (848,1691,1,0) = some P848L1691S1O0.box := by decide +kernel
theorem sourceP848L1698S2O0 : source (848,1698,2,0) = some P848L1698S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (848,1467,0,0) ∨ k = (848,1539,3,0) ∨ k = (848,1542,1,0) ∨ k = (848,1542,2,0) ∨ k = (848,1545,3,0) ∨ k = (848,1566,1,0) ∨ k = (848,1581,1,0) ∨ k = (848,1589,1,0) ∨ k = (848,1589,2,0) ∨ k = (848,1589,6,0) ∨ k = (848,1589,7,0) ∨ k = (848,1653,1,0) ∨ k = (848,1654,0,0) ∨ k = (848,1669,0,0) ∨ k = (848,1691,1,0) ∨ k = (848,1698,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0848.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P848L1467S0O0.box = b := Option.some.inj (sourceP848L1467S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0006.rowP848L1467S0O0 p w inside
  · subst k
    have same : P848L1539S3O0.box = b := Option.some.inj (sourceP848L1539S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0006.rowP848L1539S3O0 p w inside
  · subst k
    have same : P848L1542S1O0.box = b := Option.some.inj (sourceP848L1542S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0006.rowP848L1542S1O0 p w inside
  · subst k
    have same : P848L1542S2O0.box = b := Option.some.inj (sourceP848L1542S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0006.rowP848L1542S2O0 p w inside
  · subst k
    have same : P848L1545S3O0.box = b := Option.some.inj (sourceP848L1545S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0006.rowP848L1545S3O0 p w inside
  · subst k
    have same : P848L1566S1O0.box = b := Option.some.inj (sourceP848L1566S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0006.rowP848L1566S1O0 p w inside
  · subst k
    have same : P848L1581S1O0.box = b := Option.some.inj (sourceP848L1581S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0006.rowP848L1581S1O0 p w inside
  · subst k
    have same : P848L1589S1O0.box = b := Option.some.inj (sourceP848L1589S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0006.rowP848L1589S1O0 p w inside
  · subst k
    have same : P848L1589S2O0.box = b := Option.some.inj (sourceP848L1589S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0006.rowP848L1589S2O0 p w inside
  · subst k
    have same : P848L1589S6O0.box = b := Option.some.inj (sourceP848L1589S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0006.rowP848L1589S6O0 p w inside
  · subst k
    have same : P848L1589S7O0.box = b := Option.some.inj (sourceP848L1589S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0006.rowP848L1589S7O0 p w inside
  · subst k
    have same : P848L1653S1O0.box = b := Option.some.inj (sourceP848L1653S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0006.rowP848L1653S1O0 p w inside
  · subst k
    have same : P848L1654S0O0.box = b := Option.some.inj (sourceP848L1654S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0006.rowP848L1654S0O0 p w inside
  · subst k
    have same : P848L1669S0O0.box = b := Option.some.inj (sourceP848L1669S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0006.rowP848L1669S0O0 p w inside
  · subst k
    have same : P848L1691S1O0.box = b := Option.some.inj (sourceP848L1691S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0006.rowP848L1691S1O0 p w inside
  · subst k
    have same : P848L1698S2O0.box = b := Option.some.inj (sourceP848L1698S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0006.rowP848L1698S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0006
