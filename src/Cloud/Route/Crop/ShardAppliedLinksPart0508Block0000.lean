import Cloud.Route.Crop.AppliedLinksPart0508Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0508Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((508,22,1,0),P508L22S1O0.box),((508,22,3,0),P508L22S3O0.box),((508,22,5,0),P508L22S5O0.box),((508,22,8,0),P508L22S8O0.box),((508,22,10,0),P508L22S10O0.box),((508,22,11,0),P508L22S11O0.box),((508,22,12,0),P508L22S12O0.box),((508,22,14,0),P508L22S14O0.box),((508,22,16,0),P508L22S16O0.box),((508,22,18,0),P508L22S18O0.box),((508,22,22,0),P508L22S22O0.box),((508,22,25,0),P508L22S25O0.box),((508,22,27,0),P508L22S27O0.box),((508,22,28,0),P508L22S28O0.box),((508,22,29,0),P508L22S29O0.box),((508,22,30,0),P508L22S30O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP508L22S1O0 : source (508,22,1,0) = some P508L22S1O0.box := by decide +kernel
theorem sourceP508L22S3O0 : source (508,22,3,0) = some P508L22S3O0.box := by decide +kernel
theorem sourceP508L22S5O0 : source (508,22,5,0) = some P508L22S5O0.box := by decide +kernel
theorem sourceP508L22S8O0 : source (508,22,8,0) = some P508L22S8O0.box := by decide +kernel
theorem sourceP508L22S10O0 : source (508,22,10,0) = some P508L22S10O0.box := by decide +kernel
theorem sourceP508L22S11O0 : source (508,22,11,0) = some P508L22S11O0.box := by decide +kernel
theorem sourceP508L22S12O0 : source (508,22,12,0) = some P508L22S12O0.box := by decide +kernel
theorem sourceP508L22S14O0 : source (508,22,14,0) = some P508L22S14O0.box := by decide +kernel
theorem sourceP508L22S16O0 : source (508,22,16,0) = some P508L22S16O0.box := by decide +kernel
theorem sourceP508L22S18O0 : source (508,22,18,0) = some P508L22S18O0.box := by decide +kernel
theorem sourceP508L22S22O0 : source (508,22,22,0) = some P508L22S22O0.box := by decide +kernel
theorem sourceP508L22S25O0 : source (508,22,25,0) = some P508L22S25O0.box := by decide +kernel
theorem sourceP508L22S27O0 : source (508,22,27,0) = some P508L22S27O0.box := by decide +kernel
theorem sourceP508L22S28O0 : source (508,22,28,0) = some P508L22S28O0.box := by decide +kernel
theorem sourceP508L22S29O0 : source (508,22,29,0) = some P508L22S29O0.box := by decide +kernel
theorem sourceP508L22S30O0 : source (508,22,30,0) = some P508L22S30O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (508,22,1,0) ∨ k = (508,22,3,0) ∨ k = (508,22,5,0) ∨ k = (508,22,8,0) ∨ k = (508,22,10,0) ∨ k = (508,22,11,0) ∨ k = (508,22,12,0) ∨ k = (508,22,14,0) ∨ k = (508,22,16,0) ∨ k = (508,22,18,0) ∨ k = (508,22,22,0) ∨ k = (508,22,25,0) ∨ k = (508,22,27,0) ∨ k = (508,22,28,0) ∨ k = (508,22,29,0) ∨ k = (508,22,30,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0508.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P508L22S1O0.box = b := Option.some.inj (sourceP508L22S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0000.rowP508L22S1O0 p w inside
  · subst k
    have same : P508L22S3O0.box = b := Option.some.inj (sourceP508L22S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0000.rowP508L22S3O0 p w inside
  · subst k
    have same : P508L22S5O0.box = b := Option.some.inj (sourceP508L22S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0000.rowP508L22S5O0 p w inside
  · subst k
    have same : P508L22S8O0.box = b := Option.some.inj (sourceP508L22S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0000.rowP508L22S8O0 p w inside
  · subst k
    have same : P508L22S10O0.box = b := Option.some.inj (sourceP508L22S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0000.rowP508L22S10O0 p w inside
  · subst k
    have same : P508L22S11O0.box = b := Option.some.inj (sourceP508L22S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0000.rowP508L22S11O0 p w inside
  · subst k
    have same : P508L22S12O0.box = b := Option.some.inj (sourceP508L22S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0000.rowP508L22S12O0 p w inside
  · subst k
    have same : P508L22S14O0.box = b := Option.some.inj (sourceP508L22S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0000.rowP508L22S14O0 p w inside
  · subst k
    have same : P508L22S16O0.box = b := Option.some.inj (sourceP508L22S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0000.rowP508L22S16O0 p w inside
  · subst k
    have same : P508L22S18O0.box = b := Option.some.inj (sourceP508L22S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0000.rowP508L22S18O0 p w inside
  · subst k
    have same : P508L22S22O0.box = b := Option.some.inj (sourceP508L22S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0000.rowP508L22S22O0 p w inside
  · subst k
    have same : P508L22S25O0.box = b := Option.some.inj (sourceP508L22S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0000.rowP508L22S25O0 p w inside
  · subst k
    have same : P508L22S27O0.box = b := Option.some.inj (sourceP508L22S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0000.rowP508L22S27O0 p w inside
  · subst k
    have same : P508L22S28O0.box = b := Option.some.inj (sourceP508L22S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0000.rowP508L22S28O0 p w inside
  · subst k
    have same : P508L22S29O0.box = b := Option.some.inj (sourceP508L22S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0000.rowP508L22S29O0 p w inside
  · subst k
    have same : P508L22S30O0.box = b := Option.some.inj (sourceP508L22S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0508Block0000.rowP508L22S30O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0508Block0000
