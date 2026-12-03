import Cloud.Route.Crop.AppliedLinksPart1008Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart1008Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((1008,839,1,0),P1008L839S1O0.box),((1008,1652,0,0),P1008L1652S0O0.box),((1008,1652,2,0),P1008L1652S2O0.box),((1008,1658,0,0),P1008L1658S0O0.box),((1008,1658,1,0),P1008L1658S1O0.box),((1008,1658,3,0),P1008L1658S3O0.box),((1008,1691,0,0),P1008L1691S0O0.box),((1008,1691,1,0),P1008L1691S1O0.box),((1008,1691,3,0),P1008L1691S3O0.box),((1008,2091,0,0),P1008L2091S0O0.box),((1008,2308,3,0),P1008L2308S3O0.box),((1008,2308,4,0),P1008L2308S4O0.box),((1008,2308,5,0),P1008L2308S5O0.box),((1008,2308,6,0),P1008L2308S6O0.box),((1008,2308,7,0),P1008L2308S7O0.box),((1008,2308,8,0),P1008L2308S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP1008L839S1O0 : source (1008,839,1,0) = some P1008L839S1O0.box := by decide +kernel
theorem sourceP1008L1652S0O0 : source (1008,1652,0,0) = some P1008L1652S0O0.box := by decide +kernel
theorem sourceP1008L1652S2O0 : source (1008,1652,2,0) = some P1008L1652S2O0.box := by decide +kernel
theorem sourceP1008L1658S0O0 : source (1008,1658,0,0) = some P1008L1658S0O0.box := by decide +kernel
theorem sourceP1008L1658S1O0 : source (1008,1658,1,0) = some P1008L1658S1O0.box := by decide +kernel
theorem sourceP1008L1658S3O0 : source (1008,1658,3,0) = some P1008L1658S3O0.box := by decide +kernel
theorem sourceP1008L1691S0O0 : source (1008,1691,0,0) = some P1008L1691S0O0.box := by decide +kernel
theorem sourceP1008L1691S1O0 : source (1008,1691,1,0) = some P1008L1691S1O0.box := by decide +kernel
theorem sourceP1008L1691S3O0 : source (1008,1691,3,0) = some P1008L1691S3O0.box := by decide +kernel
theorem sourceP1008L2091S0O0 : source (1008,2091,0,0) = some P1008L2091S0O0.box := by decide +kernel
theorem sourceP1008L2308S3O0 : source (1008,2308,3,0) = some P1008L2308S3O0.box := by decide +kernel
theorem sourceP1008L2308S4O0 : source (1008,2308,4,0) = some P1008L2308S4O0.box := by decide +kernel
theorem sourceP1008L2308S5O0 : source (1008,2308,5,0) = some P1008L2308S5O0.box := by decide +kernel
theorem sourceP1008L2308S6O0 : source (1008,2308,6,0) = some P1008L2308S6O0.box := by decide +kernel
theorem sourceP1008L2308S7O0 : source (1008,2308,7,0) = some P1008L2308S7O0.box := by decide +kernel
theorem sourceP1008L2308S8O0 : source (1008,2308,8,0) = some P1008L2308S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (1008,839,1,0) ∨ k = (1008,1652,0,0) ∨ k = (1008,1652,2,0) ∨ k = (1008,1658,0,0) ∨ k = (1008,1658,1,0) ∨ k = (1008,1658,3,0) ∨ k = (1008,1691,0,0) ∨ k = (1008,1691,1,0) ∨ k = (1008,1691,3,0) ∨ k = (1008,2091,0,0) ∨ k = (1008,2308,3,0) ∨ k = (1008,2308,4,0) ∨ k = (1008,2308,5,0) ∨ k = (1008,2308,6,0) ∨ k = (1008,2308,7,0) ∨ k = (1008,2308,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target1008.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P1008L839S1O0.box = b := Option.some.inj (sourceP1008L839S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0000.rowP1008L839S1O0 p w inside
  · subst k
    have same : P1008L1652S0O0.box = b := Option.some.inj (sourceP1008L1652S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0000.rowP1008L1652S0O0 p w inside
  · subst k
    have same : P1008L1652S2O0.box = b := Option.some.inj (sourceP1008L1652S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0000.rowP1008L1652S2O0 p w inside
  · subst k
    have same : P1008L1658S0O0.box = b := Option.some.inj (sourceP1008L1658S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0000.rowP1008L1658S0O0 p w inside
  · subst k
    have same : P1008L1658S1O0.box = b := Option.some.inj (sourceP1008L1658S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0000.rowP1008L1658S1O0 p w inside
  · subst k
    have same : P1008L1658S3O0.box = b := Option.some.inj (sourceP1008L1658S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0000.rowP1008L1658S3O0 p w inside
  · subst k
    have same : P1008L1691S0O0.box = b := Option.some.inj (sourceP1008L1691S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0000.rowP1008L1691S0O0 p w inside
  · subst k
    have same : P1008L1691S1O0.box = b := Option.some.inj (sourceP1008L1691S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0000.rowP1008L1691S1O0 p w inside
  · subst k
    have same : P1008L1691S3O0.box = b := Option.some.inj (sourceP1008L1691S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0000.rowP1008L1691S3O0 p w inside
  · subst k
    have same : P1008L2091S0O0.box = b := Option.some.inj (sourceP1008L2091S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0000.rowP1008L2091S0O0 p w inside
  · subst k
    have same : P1008L2308S3O0.box = b := Option.some.inj (sourceP1008L2308S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0000.rowP1008L2308S3O0 p w inside
  · subst k
    have same : P1008L2308S4O0.box = b := Option.some.inj (sourceP1008L2308S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0000.rowP1008L2308S4O0 p w inside
  · subst k
    have same : P1008L2308S5O0.box = b := Option.some.inj (sourceP1008L2308S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0000.rowP1008L2308S5O0 p w inside
  · subst k
    have same : P1008L2308S6O0.box = b := Option.some.inj (sourceP1008L2308S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0000.rowP1008L2308S6O0 p w inside
  · subst k
    have same : P1008L2308S7O0.box = b := Option.some.inj (sourceP1008L2308S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0000.rowP1008L2308S7O0 p w inside
  · subst k
    have same : P1008L2308S8O0.box = b := Option.some.inj (sourceP1008L2308S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0000.rowP1008L2308S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart1008Block0000
