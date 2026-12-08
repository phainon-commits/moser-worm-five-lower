import Cloud.Route.Crop.AppliedLinksPart0113Block0037
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0037
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,4201,7,0),P113L4201S7O0.box),((113,4201,8,0),P113L4201S8O0.box),((113,4206,4,0),P113L4206S4O0.box),((113,4218,1,0),P113L4218S1O0.box),((113,4244,1,0),P113L4244S1O0.box),((113,4248,0,0),P113L4248S0O0.box),((113,4334,4,0),P113L4334S4O0.box),((113,4334,5,0),P113L4334S5O0.box),((113,4334,6,0),P113L4334S6O0.box),((113,4388,0,0),P113L4388S0O0.box),((113,4396,10,0),P113L4396S10O0.box),((113,4398,3,0),P113L4398S3O0.box),((113,4407,3,0),P113L4407S3O0.box),((113,4567,0,0),P113L4567S0O0.box),((113,4567,1,0),P113L4567S1O0.box),((113,4567,3,0),P113L4567S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L4201S7O0 : source (113,4201,7,0) = some P113L4201S7O0.box := by decide +kernel
theorem sourceP113L4201S8O0 : source (113,4201,8,0) = some P113L4201S8O0.box := by decide +kernel
theorem sourceP113L4206S4O0 : source (113,4206,4,0) = some P113L4206S4O0.box := by decide +kernel
theorem sourceP113L4218S1O0 : source (113,4218,1,0) = some P113L4218S1O0.box := by decide +kernel
theorem sourceP113L4244S1O0 : source (113,4244,1,0) = some P113L4244S1O0.box := by decide +kernel
theorem sourceP113L4248S0O0 : source (113,4248,0,0) = some P113L4248S0O0.box := by decide +kernel
theorem sourceP113L4334S4O0 : source (113,4334,4,0) = some P113L4334S4O0.box := by decide +kernel
theorem sourceP113L4334S5O0 : source (113,4334,5,0) = some P113L4334S5O0.box := by decide +kernel
theorem sourceP113L4334S6O0 : source (113,4334,6,0) = some P113L4334S6O0.box := by decide +kernel
theorem sourceP113L4388S0O0 : source (113,4388,0,0) = some P113L4388S0O0.box := by decide +kernel
theorem sourceP113L4396S10O0 : source (113,4396,10,0) = some P113L4396S10O0.box := by decide +kernel
theorem sourceP113L4398S3O0 : source (113,4398,3,0) = some P113L4398S3O0.box := by decide +kernel
theorem sourceP113L4407S3O0 : source (113,4407,3,0) = some P113L4407S3O0.box := by decide +kernel
theorem sourceP113L4567S0O0 : source (113,4567,0,0) = some P113L4567S0O0.box := by decide +kernel
theorem sourceP113L4567S1O0 : source (113,4567,1,0) = some P113L4567S1O0.box := by decide +kernel
theorem sourceP113L4567S3O0 : source (113,4567,3,0) = some P113L4567S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,4201,7,0) ∨ k = (113,4201,8,0) ∨ k = (113,4206,4,0) ∨ k = (113,4218,1,0) ∨ k = (113,4244,1,0) ∨ k = (113,4248,0,0) ∨ k = (113,4334,4,0) ∨ k = (113,4334,5,0) ∨ k = (113,4334,6,0) ∨ k = (113,4388,0,0) ∨ k = (113,4396,10,0) ∨ k = (113,4398,3,0) ∨ k = (113,4407,3,0) ∨ k = (113,4567,0,0) ∨ k = (113,4567,1,0) ∨ k = (113,4567,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L4201S7O0.box = b := Option.some.inj (sourceP113L4201S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0037.rowP113L4201S7O0 p w inside
  · subst k
    have same : P113L4201S8O0.box = b := Option.some.inj (sourceP113L4201S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0037.rowP113L4201S8O0 p w inside
  · subst k
    have same : P113L4206S4O0.box = b := Option.some.inj (sourceP113L4206S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0037.rowP113L4206S4O0 p w inside
  · subst k
    have same : P113L4218S1O0.box = b := Option.some.inj (sourceP113L4218S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0037.rowP113L4218S1O0 p w inside
  · subst k
    have same : P113L4244S1O0.box = b := Option.some.inj (sourceP113L4244S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0037.rowP113L4244S1O0 p w inside
  · subst k
    have same : P113L4248S0O0.box = b := Option.some.inj (sourceP113L4248S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0037.rowP113L4248S0O0 p w inside
  · subst k
    have same : P113L4334S4O0.box = b := Option.some.inj (sourceP113L4334S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0037.rowP113L4334S4O0 p w inside
  · subst k
    have same : P113L4334S5O0.box = b := Option.some.inj (sourceP113L4334S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0037.rowP113L4334S5O0 p w inside
  · subst k
    have same : P113L4334S6O0.box = b := Option.some.inj (sourceP113L4334S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0037.rowP113L4334S6O0 p w inside
  · subst k
    have same : P113L4388S0O0.box = b := Option.some.inj (sourceP113L4388S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0037.rowP113L4388S0O0 p w inside
  · subst k
    have same : P113L4396S10O0.box = b := Option.some.inj (sourceP113L4396S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0037.rowP113L4396S10O0 p w inside
  · subst k
    have same : P113L4398S3O0.box = b := Option.some.inj (sourceP113L4398S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0037.rowP113L4398S3O0 p w inside
  · subst k
    have same : P113L4407S3O0.box = b := Option.some.inj (sourceP113L4407S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0037.rowP113L4407S3O0 p w inside
  · subst k
    have same : P113L4567S0O0.box = b := Option.some.inj (sourceP113L4567S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0037.rowP113L4567S0O0 p w inside
  · subst k
    have same : P113L4567S1O0.box = b := Option.some.inj (sourceP113L4567S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0037.rowP113L4567S1O0 p w inside
  · subst k
    have same : P113L4567S3O0.box = b := Option.some.inj (sourceP113L4567S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0037.rowP113L4567S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0037
