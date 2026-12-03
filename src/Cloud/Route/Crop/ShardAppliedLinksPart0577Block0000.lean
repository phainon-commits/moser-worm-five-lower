import Cloud.Route.Crop.AppliedLinksPart0577Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((577,192,0,0),P577L192S0O0.box),((577,192,4,0),P577L192S4O0.box),((577,192,5,0),P577L192S5O0.box),((577,192,8,0),P577L192S8O0.box),((577,215,0,0),P577L215S0O0.box),((577,215,1,0),P577L215S1O0.box),((577,215,5,0),P577L215S5O0.box),((577,215,7,0),P577L215S7O0.box),((577,287,3,0),P577L287S3O0.box),((577,287,12,0),P577L287S12O0.box),((577,287,23,0),P577L287S23O0.box),((577,287,24,0),P577L287S24O0.box),((577,314,0,0),P577L314S0O0.box),((577,335,3,0),P577L335S3O0.box),((577,335,4,0),P577L335S4O0.box),((577,337,1,0),P577L337S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP577L192S0O0 : source (577,192,0,0) = some P577L192S0O0.box := by decide +kernel
theorem sourceP577L192S4O0 : source (577,192,4,0) = some P577L192S4O0.box := by decide +kernel
theorem sourceP577L192S5O0 : source (577,192,5,0) = some P577L192S5O0.box := by decide +kernel
theorem sourceP577L192S8O0 : source (577,192,8,0) = some P577L192S8O0.box := by decide +kernel
theorem sourceP577L215S0O0 : source (577,215,0,0) = some P577L215S0O0.box := by decide +kernel
theorem sourceP577L215S1O0 : source (577,215,1,0) = some P577L215S1O0.box := by decide +kernel
theorem sourceP577L215S5O0 : source (577,215,5,0) = some P577L215S5O0.box := by decide +kernel
theorem sourceP577L215S7O0 : source (577,215,7,0) = some P577L215S7O0.box := by decide +kernel
theorem sourceP577L287S3O0 : source (577,287,3,0) = some P577L287S3O0.box := by decide +kernel
theorem sourceP577L287S12O0 : source (577,287,12,0) = some P577L287S12O0.box := by decide +kernel
theorem sourceP577L287S23O0 : source (577,287,23,0) = some P577L287S23O0.box := by decide +kernel
theorem sourceP577L287S24O0 : source (577,287,24,0) = some P577L287S24O0.box := by decide +kernel
theorem sourceP577L314S0O0 : source (577,314,0,0) = some P577L314S0O0.box := by decide +kernel
theorem sourceP577L335S3O0 : source (577,335,3,0) = some P577L335S3O0.box := by decide +kernel
theorem sourceP577L335S4O0 : source (577,335,4,0) = some P577L335S4O0.box := by decide +kernel
theorem sourceP577L337S1O0 : source (577,337,1,0) = some P577L337S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (577,192,0,0) ∨ k = (577,192,4,0) ∨ k = (577,192,5,0) ∨ k = (577,192,8,0) ∨ k = (577,215,0,0) ∨ k = (577,215,1,0) ∨ k = (577,215,5,0) ∨ k = (577,215,7,0) ∨ k = (577,287,3,0) ∨ k = (577,287,12,0) ∨ k = (577,287,23,0) ∨ k = (577,287,24,0) ∨ k = (577,314,0,0) ∨ k = (577,335,3,0) ∨ k = (577,335,4,0) ∨ k = (577,337,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0577.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P577L192S0O0.box = b := Option.some.inj (sourceP577L192S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0000.rowP577L192S0O0 p w inside
  · subst k
    have same : P577L192S4O0.box = b := Option.some.inj (sourceP577L192S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0000.rowP577L192S4O0 p w inside
  · subst k
    have same : P577L192S5O0.box = b := Option.some.inj (sourceP577L192S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0000.rowP577L192S5O0 p w inside
  · subst k
    have same : P577L192S8O0.box = b := Option.some.inj (sourceP577L192S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0000.rowP577L192S8O0 p w inside
  · subst k
    have same : P577L215S0O0.box = b := Option.some.inj (sourceP577L215S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0000.rowP577L215S0O0 p w inside
  · subst k
    have same : P577L215S1O0.box = b := Option.some.inj (sourceP577L215S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0000.rowP577L215S1O0 p w inside
  · subst k
    have same : P577L215S5O0.box = b := Option.some.inj (sourceP577L215S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0000.rowP577L215S5O0 p w inside
  · subst k
    have same : P577L215S7O0.box = b := Option.some.inj (sourceP577L215S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0000.rowP577L215S7O0 p w inside
  · subst k
    have same : P577L287S3O0.box = b := Option.some.inj (sourceP577L287S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0000.rowP577L287S3O0 p w inside
  · subst k
    have same : P577L287S12O0.box = b := Option.some.inj (sourceP577L287S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0000.rowP577L287S12O0 p w inside
  · subst k
    have same : P577L287S23O0.box = b := Option.some.inj (sourceP577L287S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0000.rowP577L287S23O0 p w inside
  · subst k
    have same : P577L287S24O0.box = b := Option.some.inj (sourceP577L287S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0000.rowP577L287S24O0 p w inside
  · subst k
    have same : P577L314S0O0.box = b := Option.some.inj (sourceP577L314S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0000.rowP577L314S0O0 p w inside
  · subst k
    have same : P577L335S3O0.box = b := Option.some.inj (sourceP577L335S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0000.rowP577L335S3O0 p w inside
  · subst k
    have same : P577L335S4O0.box = b := Option.some.inj (sourceP577L335S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0000.rowP577L335S4O0 p w inside
  · subst k
    have same : P577L337S1O0.box = b := Option.some.inj (sourceP577L337S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0000.rowP577L337S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0000
