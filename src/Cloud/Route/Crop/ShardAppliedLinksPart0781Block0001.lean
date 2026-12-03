import Cloud.Route.Crop.AppliedLinksPart0781Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0781Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((781,131,1,0),P781L131S1O0.box),((781,131,2,0),P781L131S2O0.box),((781,131,3,0),P781L131S3O0.box),((781,131,4,0),P781L131S4O0.box),((781,131,5,0),P781L131S5O0.box),((781,131,6,0),P781L131S6O0.box),((781,131,7,0),P781L131S7O0.box),((781,131,8,0),P781L131S8O0.box),((781,139,0,0),P781L139S0O0.box),((781,139,1,0),P781L139S1O0.box),((781,139,2,0),P781L139S2O0.box),((781,139,3,0),P781L139S3O0.box),((781,139,4,0),P781L139S4O0.box),((781,139,5,0),P781L139S5O0.box),((781,139,6,0),P781L139S6O0.box),((781,139,7,0),P781L139S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP781L131S1O0 : source (781,131,1,0) = some P781L131S1O0.box := by decide +kernel
theorem sourceP781L131S2O0 : source (781,131,2,0) = some P781L131S2O0.box := by decide +kernel
theorem sourceP781L131S3O0 : source (781,131,3,0) = some P781L131S3O0.box := by decide +kernel
theorem sourceP781L131S4O0 : source (781,131,4,0) = some P781L131S4O0.box := by decide +kernel
theorem sourceP781L131S5O0 : source (781,131,5,0) = some P781L131S5O0.box := by decide +kernel
theorem sourceP781L131S6O0 : source (781,131,6,0) = some P781L131S6O0.box := by decide +kernel
theorem sourceP781L131S7O0 : source (781,131,7,0) = some P781L131S7O0.box := by decide +kernel
theorem sourceP781L131S8O0 : source (781,131,8,0) = some P781L131S8O0.box := by decide +kernel
theorem sourceP781L139S0O0 : source (781,139,0,0) = some P781L139S0O0.box := by decide +kernel
theorem sourceP781L139S1O0 : source (781,139,1,0) = some P781L139S1O0.box := by decide +kernel
theorem sourceP781L139S2O0 : source (781,139,2,0) = some P781L139S2O0.box := by decide +kernel
theorem sourceP781L139S3O0 : source (781,139,3,0) = some P781L139S3O0.box := by decide +kernel
theorem sourceP781L139S4O0 : source (781,139,4,0) = some P781L139S4O0.box := by decide +kernel
theorem sourceP781L139S5O0 : source (781,139,5,0) = some P781L139S5O0.box := by decide +kernel
theorem sourceP781L139S6O0 : source (781,139,6,0) = some P781L139S6O0.box := by decide +kernel
theorem sourceP781L139S7O0 : source (781,139,7,0) = some P781L139S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (781,131,1,0) ∨ k = (781,131,2,0) ∨ k = (781,131,3,0) ∨ k = (781,131,4,0) ∨ k = (781,131,5,0) ∨ k = (781,131,6,0) ∨ k = (781,131,7,0) ∨ k = (781,131,8,0) ∨ k = (781,139,0,0) ∨ k = (781,139,1,0) ∨ k = (781,139,2,0) ∨ k = (781,139,3,0) ∨ k = (781,139,4,0) ∨ k = (781,139,5,0) ∨ k = (781,139,6,0) ∨ k = (781,139,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0781.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P781L131S1O0.box = b := Option.some.inj (sourceP781L131S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0001.rowP781L131S1O0 p w inside
  · subst k
    have same : P781L131S2O0.box = b := Option.some.inj (sourceP781L131S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0001.rowP781L131S2O0 p w inside
  · subst k
    have same : P781L131S3O0.box = b := Option.some.inj (sourceP781L131S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0001.rowP781L131S3O0 p w inside
  · subst k
    have same : P781L131S4O0.box = b := Option.some.inj (sourceP781L131S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0001.rowP781L131S4O0 p w inside
  · subst k
    have same : P781L131S5O0.box = b := Option.some.inj (sourceP781L131S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0001.rowP781L131S5O0 p w inside
  · subst k
    have same : P781L131S6O0.box = b := Option.some.inj (sourceP781L131S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0001.rowP781L131S6O0 p w inside
  · subst k
    have same : P781L131S7O0.box = b := Option.some.inj (sourceP781L131S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0001.rowP781L131S7O0 p w inside
  · subst k
    have same : P781L131S8O0.box = b := Option.some.inj (sourceP781L131S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0001.rowP781L131S8O0 p w inside
  · subst k
    have same : P781L139S0O0.box = b := Option.some.inj (sourceP781L139S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0001.rowP781L139S0O0 p w inside
  · subst k
    have same : P781L139S1O0.box = b := Option.some.inj (sourceP781L139S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0001.rowP781L139S1O0 p w inside
  · subst k
    have same : P781L139S2O0.box = b := Option.some.inj (sourceP781L139S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0001.rowP781L139S2O0 p w inside
  · subst k
    have same : P781L139S3O0.box = b := Option.some.inj (sourceP781L139S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0001.rowP781L139S3O0 p w inside
  · subst k
    have same : P781L139S4O0.box = b := Option.some.inj (sourceP781L139S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0001.rowP781L139S4O0 p w inside
  · subst k
    have same : P781L139S5O0.box = b := Option.some.inj (sourceP781L139S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0001.rowP781L139S5O0 p w inside
  · subst k
    have same : P781L139S6O0.box = b := Option.some.inj (sourceP781L139S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0001.rowP781L139S6O0 p w inside
  · subst k
    have same : P781L139S7O0.box = b := Option.some.inj (sourceP781L139S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0001.rowP781L139S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0781Block0001
