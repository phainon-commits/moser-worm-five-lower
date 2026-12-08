import Cloud.Route.Crop.AppliedLinksPart0113Block0040
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0040
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,5414,5,0),P113L5414S5O0.box),((113,5414,6,0),P113L5414S6O0.box),((113,5414,7,0),P113L5414S7O0.box),((113,5414,8,0),P113L5414S8O0.box),((113,5437,1,0),P113L5437S1O0.box),((113,5437,3,0),P113L5437S3O0.box),((113,5437,4,0),P113L5437S4O0.box),((113,5451,0,0),P113L5451S0O0.box),((113,5451,1,0),P113L5451S1O0.box),((113,5451,8,0),P113L5451S8O0.box),((113,5456,0,0),P113L5456S0O0.box),((113,5456,1,0),P113L5456S1O0.box),((113,5456,2,0),P113L5456S2O0.box),((113,5456,3,0),P113L5456S3O0.box),((113,5458,0,0),P113L5458S0O0.box),((113,5458,2,0),P113L5458S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L5414S5O0 : source (113,5414,5,0) = some P113L5414S5O0.box := by decide +kernel
theorem sourceP113L5414S6O0 : source (113,5414,6,0) = some P113L5414S6O0.box := by decide +kernel
theorem sourceP113L5414S7O0 : source (113,5414,7,0) = some P113L5414S7O0.box := by decide +kernel
theorem sourceP113L5414S8O0 : source (113,5414,8,0) = some P113L5414S8O0.box := by decide +kernel
theorem sourceP113L5437S1O0 : source (113,5437,1,0) = some P113L5437S1O0.box := by decide +kernel
theorem sourceP113L5437S3O0 : source (113,5437,3,0) = some P113L5437S3O0.box := by decide +kernel
theorem sourceP113L5437S4O0 : source (113,5437,4,0) = some P113L5437S4O0.box := by decide +kernel
theorem sourceP113L5451S0O0 : source (113,5451,0,0) = some P113L5451S0O0.box := by decide +kernel
theorem sourceP113L5451S1O0 : source (113,5451,1,0) = some P113L5451S1O0.box := by decide +kernel
theorem sourceP113L5451S8O0 : source (113,5451,8,0) = some P113L5451S8O0.box := by decide +kernel
theorem sourceP113L5456S0O0 : source (113,5456,0,0) = some P113L5456S0O0.box := by decide +kernel
theorem sourceP113L5456S1O0 : source (113,5456,1,0) = some P113L5456S1O0.box := by decide +kernel
theorem sourceP113L5456S2O0 : source (113,5456,2,0) = some P113L5456S2O0.box := by decide +kernel
theorem sourceP113L5456S3O0 : source (113,5456,3,0) = some P113L5456S3O0.box := by decide +kernel
theorem sourceP113L5458S0O0 : source (113,5458,0,0) = some P113L5458S0O0.box := by decide +kernel
theorem sourceP113L5458S2O0 : source (113,5458,2,0) = some P113L5458S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,5414,5,0) ∨ k = (113,5414,6,0) ∨ k = (113,5414,7,0) ∨ k = (113,5414,8,0) ∨ k = (113,5437,1,0) ∨ k = (113,5437,3,0) ∨ k = (113,5437,4,0) ∨ k = (113,5451,0,0) ∨ k = (113,5451,1,0) ∨ k = (113,5451,8,0) ∨ k = (113,5456,0,0) ∨ k = (113,5456,1,0) ∨ k = (113,5456,2,0) ∨ k = (113,5456,3,0) ∨ k = (113,5458,0,0) ∨ k = (113,5458,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L5414S5O0.box = b := Option.some.inj (sourceP113L5414S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0040.rowP113L5414S5O0 p w inside
  · subst k
    have same : P113L5414S6O0.box = b := Option.some.inj (sourceP113L5414S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0040.rowP113L5414S6O0 p w inside
  · subst k
    have same : P113L5414S7O0.box = b := Option.some.inj (sourceP113L5414S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0040.rowP113L5414S7O0 p w inside
  · subst k
    have same : P113L5414S8O0.box = b := Option.some.inj (sourceP113L5414S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0040.rowP113L5414S8O0 p w inside
  · subst k
    have same : P113L5437S1O0.box = b := Option.some.inj (sourceP113L5437S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0040.rowP113L5437S1O0 p w inside
  · subst k
    have same : P113L5437S3O0.box = b := Option.some.inj (sourceP113L5437S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0040.rowP113L5437S3O0 p w inside
  · subst k
    have same : P113L5437S4O0.box = b := Option.some.inj (sourceP113L5437S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0040.rowP113L5437S4O0 p w inside
  · subst k
    have same : P113L5451S0O0.box = b := Option.some.inj (sourceP113L5451S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0040.rowP113L5451S0O0 p w inside
  · subst k
    have same : P113L5451S1O0.box = b := Option.some.inj (sourceP113L5451S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0040.rowP113L5451S1O0 p w inside
  · subst k
    have same : P113L5451S8O0.box = b := Option.some.inj (sourceP113L5451S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0040.rowP113L5451S8O0 p w inside
  · subst k
    have same : P113L5456S0O0.box = b := Option.some.inj (sourceP113L5456S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0040.rowP113L5456S0O0 p w inside
  · subst k
    have same : P113L5456S1O0.box = b := Option.some.inj (sourceP113L5456S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0040.rowP113L5456S1O0 p w inside
  · subst k
    have same : P113L5456S2O0.box = b := Option.some.inj (sourceP113L5456S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0040.rowP113L5456S2O0 p w inside
  · subst k
    have same : P113L5456S3O0.box = b := Option.some.inj (sourceP113L5456S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0040.rowP113L5456S3O0 p w inside
  · subst k
    have same : P113L5458S0O0.box = b := Option.some.inj (sourceP113L5458S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0040.rowP113L5458S0O0 p w inside
  · subst k
    have same : P113L5458S2O0.box = b := Option.some.inj (sourceP113L5458S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0040.rowP113L5458S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0040
