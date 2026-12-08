import Cloud.Route.Crop.AppliedLinksPart0131Block0010
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0131Block0010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((131,2504,8,0),P131L2504S8O0.box),((131,2509,0,0),P131L2509S0O0.box),((131,2509,1,0),P131L2509S1O0.box),((131,2509,2,0),P131L2509S2O0.box),((131,2552,0,0),P131L2552S0O0.box),((131,2552,1,0),P131L2552S1O0.box),((131,2552,2,0),P131L2552S2O0.box),((131,2552,3,0),P131L2552S3O0.box),((131,2811,0,0),P131L2811S0O0.box),((131,2811,1,0),P131L2811S1O0.box),((131,2811,2,0),P131L2811S2O0.box),((131,2811,3,0),P131L2811S3O0.box),((131,2811,4,0),P131L2811S4O0.box),((131,2811,5,0),P131L2811S5O0.box),((131,2811,6,0),P131L2811S6O0.box),((131,2811,7,0),P131L2811S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP131L2504S8O0 : source (131,2504,8,0) = some P131L2504S8O0.box := by decide +kernel
theorem sourceP131L2509S0O0 : source (131,2509,0,0) = some P131L2509S0O0.box := by decide +kernel
theorem sourceP131L2509S1O0 : source (131,2509,1,0) = some P131L2509S1O0.box := by decide +kernel
theorem sourceP131L2509S2O0 : source (131,2509,2,0) = some P131L2509S2O0.box := by decide +kernel
theorem sourceP131L2552S0O0 : source (131,2552,0,0) = some P131L2552S0O0.box := by decide +kernel
theorem sourceP131L2552S1O0 : source (131,2552,1,0) = some P131L2552S1O0.box := by decide +kernel
theorem sourceP131L2552S2O0 : source (131,2552,2,0) = some P131L2552S2O0.box := by decide +kernel
theorem sourceP131L2552S3O0 : source (131,2552,3,0) = some P131L2552S3O0.box := by decide +kernel
theorem sourceP131L2811S0O0 : source (131,2811,0,0) = some P131L2811S0O0.box := by decide +kernel
theorem sourceP131L2811S1O0 : source (131,2811,1,0) = some P131L2811S1O0.box := by decide +kernel
theorem sourceP131L2811S2O0 : source (131,2811,2,0) = some P131L2811S2O0.box := by decide +kernel
theorem sourceP131L2811S3O0 : source (131,2811,3,0) = some P131L2811S3O0.box := by decide +kernel
theorem sourceP131L2811S4O0 : source (131,2811,4,0) = some P131L2811S4O0.box := by decide +kernel
theorem sourceP131L2811S5O0 : source (131,2811,5,0) = some P131L2811S5O0.box := by decide +kernel
theorem sourceP131L2811S6O0 : source (131,2811,6,0) = some P131L2811S6O0.box := by decide +kernel
theorem sourceP131L2811S7O0 : source (131,2811,7,0) = some P131L2811S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (131,2504,8,0) ∨ k = (131,2509,0,0) ∨ k = (131,2509,1,0) ∨ k = (131,2509,2,0) ∨ k = (131,2552,0,0) ∨ k = (131,2552,1,0) ∨ k = (131,2552,2,0) ∨ k = (131,2552,3,0) ∨ k = (131,2811,0,0) ∨ k = (131,2811,1,0) ∨ k = (131,2811,2,0) ∨ k = (131,2811,3,0) ∨ k = (131,2811,4,0) ∨ k = (131,2811,5,0) ∨ k = (131,2811,6,0) ∨ k = (131,2811,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0131.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P131L2504S8O0.box = b := Option.some.inj (sourceP131L2504S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0010.rowP131L2504S8O0 p w inside
  · subst k
    have same : P131L2509S0O0.box = b := Option.some.inj (sourceP131L2509S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0010.rowP131L2509S0O0 p w inside
  · subst k
    have same : P131L2509S1O0.box = b := Option.some.inj (sourceP131L2509S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0010.rowP131L2509S1O0 p w inside
  · subst k
    have same : P131L2509S2O0.box = b := Option.some.inj (sourceP131L2509S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0010.rowP131L2509S2O0 p w inside
  · subst k
    have same : P131L2552S0O0.box = b := Option.some.inj (sourceP131L2552S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0010.rowP131L2552S0O0 p w inside
  · subst k
    have same : P131L2552S1O0.box = b := Option.some.inj (sourceP131L2552S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0010.rowP131L2552S1O0 p w inside
  · subst k
    have same : P131L2552S2O0.box = b := Option.some.inj (sourceP131L2552S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0010.rowP131L2552S2O0 p w inside
  · subst k
    have same : P131L2552S3O0.box = b := Option.some.inj (sourceP131L2552S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0010.rowP131L2552S3O0 p w inside
  · subst k
    have same : P131L2811S0O0.box = b := Option.some.inj (sourceP131L2811S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0010.rowP131L2811S0O0 p w inside
  · subst k
    have same : P131L2811S1O0.box = b := Option.some.inj (sourceP131L2811S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0010.rowP131L2811S1O0 p w inside
  · subst k
    have same : P131L2811S2O0.box = b := Option.some.inj (sourceP131L2811S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0010.rowP131L2811S2O0 p w inside
  · subst k
    have same : P131L2811S3O0.box = b := Option.some.inj (sourceP131L2811S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0010.rowP131L2811S3O0 p w inside
  · subst k
    have same : P131L2811S4O0.box = b := Option.some.inj (sourceP131L2811S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0010.rowP131L2811S4O0 p w inside
  · subst k
    have same : P131L2811S5O0.box = b := Option.some.inj (sourceP131L2811S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0010.rowP131L2811S5O0 p w inside
  · subst k
    have same : P131L2811S6O0.box = b := Option.some.inj (sourceP131L2811S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0010.rowP131L2811S6O0 p w inside
  · subst k
    have same : P131L2811S7O0.box = b := Option.some.inj (sourceP131L2811S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0010.rowP131L2811S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0131Block0010
