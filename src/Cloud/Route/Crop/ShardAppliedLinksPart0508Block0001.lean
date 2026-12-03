import Cloud.Route.Crop.AppliedLinksPart0508Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0508Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((508,58,1,0),P508L58S1O0.box),((508,58,2,0),P508L58S2O0.box),((508,58,3,0),P508L58S3O0.box),((508,58,4,0),P508L58S4O0.box),((508,58,7,0),P508L58S7O0.box),((508,58,8,0),P508L58S8O0.box),((508,58,9,0),P508L58S9O0.box),((508,58,10,0),P508L58S10O0.box),((508,58,11,0),P508L58S11O0.box),((508,58,12,0),P508L58S12O0.box),((508,58,18,0),P508L58S18O0.box),((508,73,0,0),P508L73S0O0.box),((508,73,1,0),P508L73S1O0.box),((508,73,2,0),P508L73S2O0.box),((508,73,10,0),P508L73S10O0.box),((508,73,11,0),P508L73S11O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP508L58S1O0 : source (508,58,1,0) = some P508L58S1O0.box := by decide +kernel
theorem sourceP508L58S2O0 : source (508,58,2,0) = some P508L58S2O0.box := by decide +kernel
theorem sourceP508L58S3O0 : source (508,58,3,0) = some P508L58S3O0.box := by decide +kernel
theorem sourceP508L58S4O0 : source (508,58,4,0) = some P508L58S4O0.box := by decide +kernel
theorem sourceP508L58S7O0 : source (508,58,7,0) = some P508L58S7O0.box := by decide +kernel
theorem sourceP508L58S8O0 : source (508,58,8,0) = some P508L58S8O0.box := by decide +kernel
theorem sourceP508L58S9O0 : source (508,58,9,0) = some P508L58S9O0.box := by decide +kernel
theorem sourceP508L58S10O0 : source (508,58,10,0) = some P508L58S10O0.box := by decide +kernel
theorem sourceP508L58S11O0 : source (508,58,11,0) = some P508L58S11O0.box := by decide +kernel
theorem sourceP508L58S12O0 : source (508,58,12,0) = some P508L58S12O0.box := by decide +kernel
theorem sourceP508L58S18O0 : source (508,58,18,0) = some P508L58S18O0.box := by decide +kernel
theorem sourceP508L73S0O0 : source (508,73,0,0) = some P508L73S0O0.box := by decide +kernel
theorem sourceP508L73S1O0 : source (508,73,1,0) = some P508L73S1O0.box := by decide +kernel
theorem sourceP508L73S2O0 : source (508,73,2,0) = some P508L73S2O0.box := by decide +kernel
theorem sourceP508L73S10O0 : source (508,73,10,0) = some P508L73S10O0.box := by decide +kernel
theorem sourceP508L73S11O0 : source (508,73,11,0) = some P508L73S11O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (508,58,1,0) ∨ k = (508,58,2,0) ∨ k = (508,58,3,0) ∨ k = (508,58,4,0) ∨ k = (508,58,7,0) ∨ k = (508,58,8,0) ∨ k = (508,58,9,0) ∨ k = (508,58,10,0) ∨ k = (508,58,11,0) ∨ k = (508,58,12,0) ∨ k = (508,58,18,0) ∨ k = (508,73,0,0) ∨ k = (508,73,1,0) ∨ k = (508,73,2,0) ∨ k = (508,73,10,0) ∨ k = (508,73,11,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0508.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P508L58S1O0.box = b := Option.some.inj (sourceP508L58S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0001.rowP508L58S1O0 p w inside
  · subst k
    have same : P508L58S2O0.box = b := Option.some.inj (sourceP508L58S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0001.rowP508L58S2O0 p w inside
  · subst k
    have same : P508L58S3O0.box = b := Option.some.inj (sourceP508L58S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0001.rowP508L58S3O0 p w inside
  · subst k
    have same : P508L58S4O0.box = b := Option.some.inj (sourceP508L58S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0001.rowP508L58S4O0 p w inside
  · subst k
    have same : P508L58S7O0.box = b := Option.some.inj (sourceP508L58S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0001.rowP508L58S7O0 p w inside
  · subst k
    have same : P508L58S8O0.box = b := Option.some.inj (sourceP508L58S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0001.rowP508L58S8O0 p w inside
  · subst k
    have same : P508L58S9O0.box = b := Option.some.inj (sourceP508L58S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0001.rowP508L58S9O0 p w inside
  · subst k
    have same : P508L58S10O0.box = b := Option.some.inj (sourceP508L58S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0001.rowP508L58S10O0 p w inside
  · subst k
    have same : P508L58S11O0.box = b := Option.some.inj (sourceP508L58S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0001.rowP508L58S11O0 p w inside
  · subst k
    have same : P508L58S12O0.box = b := Option.some.inj (sourceP508L58S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0001.rowP508L58S12O0 p w inside
  · subst k
    have same : P508L58S18O0.box = b := Option.some.inj (sourceP508L58S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0001.rowP508L58S18O0 p w inside
  · subst k
    have same : P508L73S0O0.box = b := Option.some.inj (sourceP508L73S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0001.rowP508L73S0O0 p w inside
  · subst k
    have same : P508L73S1O0.box = b := Option.some.inj (sourceP508L73S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0001.rowP508L73S1O0 p w inside
  · subst k
    have same : P508L73S2O0.box = b := Option.some.inj (sourceP508L73S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0001.rowP508L73S2O0 p w inside
  · subst k
    have same : P508L73S10O0.box = b := Option.some.inj (sourceP508L73S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0001.rowP508L73S10O0 p w inside
  · subst k
    have same : P508L73S11O0.box = b := Option.some.inj (sourceP508L73S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0001.rowP508L73S11O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0508Block0001
