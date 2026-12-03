import Cloud.Route.Crop.AppliedLinksPart0270Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,1441,2,0),P270L1441S2O0.box),((270,1441,3,0),P270L1441S3O0.box),((270,1480,1,0),P270L1480S1O0.box),((270,1738,0,0),P270L1738S0O0.box),((270,1738,1,0),P270L1738S1O0.box),((270,1809,2,0),P270L1809S2O0.box),((270,1984,1,0),P270L1984S1O0.box),((270,1984,3,0),P270L1984S3O0.box),((270,2014,0,0),P270L2014S0O0.box),((270,2014,1,0),P270L2014S1O0.box),((270,2014,2,0),P270L2014S2O0.box),((270,2192,1,0),P270L2192S1O0.box),((270,2192,7,0),P270L2192S7O0.box),((270,2192,10,0),P270L2192S10O0.box),((270,2192,11,0),P270L2192S11O0.box),((270,3355,2,0),P270L3355S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L1441S2O0 : source (270,1441,2,0) = some P270L1441S2O0.box := by decide +kernel
theorem sourceP270L1441S3O0 : source (270,1441,3,0) = some P270L1441S3O0.box := by decide +kernel
theorem sourceP270L1480S1O0 : source (270,1480,1,0) = some P270L1480S1O0.box := by decide +kernel
theorem sourceP270L1738S0O0 : source (270,1738,0,0) = some P270L1738S0O0.box := by decide +kernel
theorem sourceP270L1738S1O0 : source (270,1738,1,0) = some P270L1738S1O0.box := by decide +kernel
theorem sourceP270L1809S2O0 : source (270,1809,2,0) = some P270L1809S2O0.box := by decide +kernel
theorem sourceP270L1984S1O0 : source (270,1984,1,0) = some P270L1984S1O0.box := by decide +kernel
theorem sourceP270L1984S3O0 : source (270,1984,3,0) = some P270L1984S3O0.box := by decide +kernel
theorem sourceP270L2014S0O0 : source (270,2014,0,0) = some P270L2014S0O0.box := by decide +kernel
theorem sourceP270L2014S1O0 : source (270,2014,1,0) = some P270L2014S1O0.box := by decide +kernel
theorem sourceP270L2014S2O0 : source (270,2014,2,0) = some P270L2014S2O0.box := by decide +kernel
theorem sourceP270L2192S1O0 : source (270,2192,1,0) = some P270L2192S1O0.box := by decide +kernel
theorem sourceP270L2192S7O0 : source (270,2192,7,0) = some P270L2192S7O0.box := by decide +kernel
theorem sourceP270L2192S10O0 : source (270,2192,10,0) = some P270L2192S10O0.box := by decide +kernel
theorem sourceP270L2192S11O0 : source (270,2192,11,0) = some P270L2192S11O0.box := by decide +kernel
theorem sourceP270L3355S2O0 : source (270,3355,2,0) = some P270L3355S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,1441,2,0) ∨ k = (270,1441,3,0) ∨ k = (270,1480,1,0) ∨ k = (270,1738,0,0) ∨ k = (270,1738,1,0) ∨ k = (270,1809,2,0) ∨ k = (270,1984,1,0) ∨ k = (270,1984,3,0) ∨ k = (270,2014,0,0) ∨ k = (270,2014,1,0) ∨ k = (270,2014,2,0) ∨ k = (270,2192,1,0) ∨ k = (270,2192,7,0) ∨ k = (270,2192,10,0) ∨ k = (270,2192,11,0) ∨ k = (270,3355,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L1441S2O0.box = b := Option.some.inj (sourceP270L1441S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0003.rowP270L1441S2O0 p w inside
  · subst k
    have same : P270L1441S3O0.box = b := Option.some.inj (sourceP270L1441S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0003.rowP270L1441S3O0 p w inside
  · subst k
    have same : P270L1480S1O0.box = b := Option.some.inj (sourceP270L1480S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0003.rowP270L1480S1O0 p w inside
  · subst k
    have same : P270L1738S0O0.box = b := Option.some.inj (sourceP270L1738S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0003.rowP270L1738S0O0 p w inside
  · subst k
    have same : P270L1738S1O0.box = b := Option.some.inj (sourceP270L1738S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0003.rowP270L1738S1O0 p w inside
  · subst k
    have same : P270L1809S2O0.box = b := Option.some.inj (sourceP270L1809S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0003.rowP270L1809S2O0 p w inside
  · subst k
    have same : P270L1984S1O0.box = b := Option.some.inj (sourceP270L1984S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0003.rowP270L1984S1O0 p w inside
  · subst k
    have same : P270L1984S3O0.box = b := Option.some.inj (sourceP270L1984S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0003.rowP270L1984S3O0 p w inside
  · subst k
    have same : P270L2014S0O0.box = b := Option.some.inj (sourceP270L2014S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0003.rowP270L2014S0O0 p w inside
  · subst k
    have same : P270L2014S1O0.box = b := Option.some.inj (sourceP270L2014S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0003.rowP270L2014S1O0 p w inside
  · subst k
    have same : P270L2014S2O0.box = b := Option.some.inj (sourceP270L2014S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0003.rowP270L2014S2O0 p w inside
  · subst k
    have same : P270L2192S1O0.box = b := Option.some.inj (sourceP270L2192S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0003.rowP270L2192S1O0 p w inside
  · subst k
    have same : P270L2192S7O0.box = b := Option.some.inj (sourceP270L2192S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0003.rowP270L2192S7O0 p w inside
  · subst k
    have same : P270L2192S10O0.box = b := Option.some.inj (sourceP270L2192S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0003.rowP270L2192S10O0 p w inside
  · subst k
    have same : P270L2192S11O0.box = b := Option.some.inj (sourceP270L2192S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0003.rowP270L2192S11O0 p w inside
  · subst k
    have same : P270L3355S2O0.box = b := Option.some.inj (sourceP270L3355S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0003.rowP270L3355S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0003
