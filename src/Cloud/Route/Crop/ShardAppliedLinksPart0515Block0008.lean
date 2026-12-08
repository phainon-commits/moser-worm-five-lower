import Cloud.Route.Crop.AppliedLinksPart0515Block0008
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((515,1627,3,0),P515L1627S3O0.box),((515,1633,2,0),P515L1633S2O0.box),((515,1633,3,0),P515L1633S3O0.box),((515,1653,0,0),P515L1653S0O0.box),((515,1653,2,0),P515L1653S2O0.box),((515,1653,3,0),P515L1653S3O0.box),((515,1653,4,0),P515L1653S4O0.box),((515,1653,7,0),P515L1653S7O0.box),((515,1653,8,0),P515L1653S8O0.box),((515,1653,9,0),P515L1653S9O0.box),((515,1653,10,0),P515L1653S10O0.box),((515,1653,11,0),P515L1653S11O0.box),((515,1653,12,0),P515L1653S12O0.box),((515,1653,15,0),P515L1653S15O0.box),((515,1653,18,0),P515L1653S18O0.box),((515,1654,0,0),P515L1654S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP515L1627S3O0 : source (515,1627,3,0) = some P515L1627S3O0.box := by decide +kernel
theorem sourceP515L1633S2O0 : source (515,1633,2,0) = some P515L1633S2O0.box := by decide +kernel
theorem sourceP515L1633S3O0 : source (515,1633,3,0) = some P515L1633S3O0.box := by decide +kernel
theorem sourceP515L1653S0O0 : source (515,1653,0,0) = some P515L1653S0O0.box := by decide +kernel
theorem sourceP515L1653S2O0 : source (515,1653,2,0) = some P515L1653S2O0.box := by decide +kernel
theorem sourceP515L1653S3O0 : source (515,1653,3,0) = some P515L1653S3O0.box := by decide +kernel
theorem sourceP515L1653S4O0 : source (515,1653,4,0) = some P515L1653S4O0.box := by decide +kernel
theorem sourceP515L1653S7O0 : source (515,1653,7,0) = some P515L1653S7O0.box := by decide +kernel
theorem sourceP515L1653S8O0 : source (515,1653,8,0) = some P515L1653S8O0.box := by decide +kernel
theorem sourceP515L1653S9O0 : source (515,1653,9,0) = some P515L1653S9O0.box := by decide +kernel
theorem sourceP515L1653S10O0 : source (515,1653,10,0) = some P515L1653S10O0.box := by decide +kernel
theorem sourceP515L1653S11O0 : source (515,1653,11,0) = some P515L1653S11O0.box := by decide +kernel
theorem sourceP515L1653S12O0 : source (515,1653,12,0) = some P515L1653S12O0.box := by decide +kernel
theorem sourceP515L1653S15O0 : source (515,1653,15,0) = some P515L1653S15O0.box := by decide +kernel
theorem sourceP515L1653S18O0 : source (515,1653,18,0) = some P515L1653S18O0.box := by decide +kernel
theorem sourceP515L1654S0O0 : source (515,1654,0,0) = some P515L1654S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (515,1627,3,0) ∨ k = (515,1633,2,0) ∨ k = (515,1633,3,0) ∨ k = (515,1653,0,0) ∨ k = (515,1653,2,0) ∨ k = (515,1653,3,0) ∨ k = (515,1653,4,0) ∨ k = (515,1653,7,0) ∨ k = (515,1653,8,0) ∨ k = (515,1653,9,0) ∨ k = (515,1653,10,0) ∨ k = (515,1653,11,0) ∨ k = (515,1653,12,0) ∨ k = (515,1653,15,0) ∨ k = (515,1653,18,0) ∨ k = (515,1654,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0515.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P515L1627S3O0.box = b := Option.some.inj (sourceP515L1627S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0008.rowP515L1627S3O0 p w inside
  · subst k
    have same : P515L1633S2O0.box = b := Option.some.inj (sourceP515L1633S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0008.rowP515L1633S2O0 p w inside
  · subst k
    have same : P515L1633S3O0.box = b := Option.some.inj (sourceP515L1633S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0008.rowP515L1633S3O0 p w inside
  · subst k
    have same : P515L1653S0O0.box = b := Option.some.inj (sourceP515L1653S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0008.rowP515L1653S0O0 p w inside
  · subst k
    have same : P515L1653S2O0.box = b := Option.some.inj (sourceP515L1653S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0008.rowP515L1653S2O0 p w inside
  · subst k
    have same : P515L1653S3O0.box = b := Option.some.inj (sourceP515L1653S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0008.rowP515L1653S3O0 p w inside
  · subst k
    have same : P515L1653S4O0.box = b := Option.some.inj (sourceP515L1653S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0008.rowP515L1653S4O0 p w inside
  · subst k
    have same : P515L1653S7O0.box = b := Option.some.inj (sourceP515L1653S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0008.rowP515L1653S7O0 p w inside
  · subst k
    have same : P515L1653S8O0.box = b := Option.some.inj (sourceP515L1653S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0008.rowP515L1653S8O0 p w inside
  · subst k
    have same : P515L1653S9O0.box = b := Option.some.inj (sourceP515L1653S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0008.rowP515L1653S9O0 p w inside
  · subst k
    have same : P515L1653S10O0.box = b := Option.some.inj (sourceP515L1653S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0008.rowP515L1653S10O0 p w inside
  · subst k
    have same : P515L1653S11O0.box = b := Option.some.inj (sourceP515L1653S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0008.rowP515L1653S11O0 p w inside
  · subst k
    have same : P515L1653S12O0.box = b := Option.some.inj (sourceP515L1653S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0008.rowP515L1653S12O0 p w inside
  · subst k
    have same : P515L1653S15O0.box = b := Option.some.inj (sourceP515L1653S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0008.rowP515L1653S15O0 p w inside
  · subst k
    have same : P515L1653S18O0.box = b := Option.some.inj (sourceP515L1653S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0008.rowP515L1653S18O0 p w inside
  · subst k
    have same : P515L1654S0O0.box = b := Option.some.inj (sourceP515L1654S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0008.rowP515L1654S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0008
