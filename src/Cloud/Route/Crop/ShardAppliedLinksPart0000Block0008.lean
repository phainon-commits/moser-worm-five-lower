import Cloud.Route.Crop.AppliedLinksPart0000Block0008
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,6023,4,0),P0L6023S4O0.box),((0,6032,0,0),P0L6032S0O0.box),((0,6032,1,0),P0L6032S1O0.box),((0,6032,2,0),P0L6032S2O0.box),((0,6032,3,0),P0L6032S3O0.box),((0,6032,4,0),P0L6032S4O0.box),((0,6084,2,0),P0L6084S2O0.box),((0,6084,3,0),P0L6084S3O0.box),((0,6084,7,0),P0L6084S7O0.box),((0,6084,8,0),P0L6084S8O0.box),((0,6084,9,0),P0L6084S9O0.box),((0,6094,1,0),P0L6094S1O0.box),((0,6094,3,0),P0L6094S3O0.box),((0,6101,0,0),P0L6101S0O0.box),((0,6123,0,0),P0L6123S0O0.box),((0,6123,2,0),P0L6123S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L6023S4O0 : source (0,6023,4,0) = some P0L6023S4O0.box := by decide +kernel
theorem sourceP0L6032S0O0 : source (0,6032,0,0) = some P0L6032S0O0.box := by decide +kernel
theorem sourceP0L6032S1O0 : source (0,6032,1,0) = some P0L6032S1O0.box := by decide +kernel
theorem sourceP0L6032S2O0 : source (0,6032,2,0) = some P0L6032S2O0.box := by decide +kernel
theorem sourceP0L6032S3O0 : source (0,6032,3,0) = some P0L6032S3O0.box := by decide +kernel
theorem sourceP0L6032S4O0 : source (0,6032,4,0) = some P0L6032S4O0.box := by decide +kernel
theorem sourceP0L6084S2O0 : source (0,6084,2,0) = some P0L6084S2O0.box := by decide +kernel
theorem sourceP0L6084S3O0 : source (0,6084,3,0) = some P0L6084S3O0.box := by decide +kernel
theorem sourceP0L6084S7O0 : source (0,6084,7,0) = some P0L6084S7O0.box := by decide +kernel
theorem sourceP0L6084S8O0 : source (0,6084,8,0) = some P0L6084S8O0.box := by decide +kernel
theorem sourceP0L6084S9O0 : source (0,6084,9,0) = some P0L6084S9O0.box := by decide +kernel
theorem sourceP0L6094S1O0 : source (0,6094,1,0) = some P0L6094S1O0.box := by decide +kernel
theorem sourceP0L6094S3O0 : source (0,6094,3,0) = some P0L6094S3O0.box := by decide +kernel
theorem sourceP0L6101S0O0 : source (0,6101,0,0) = some P0L6101S0O0.box := by decide +kernel
theorem sourceP0L6123S0O0 : source (0,6123,0,0) = some P0L6123S0O0.box := by decide +kernel
theorem sourceP0L6123S2O0 : source (0,6123,2,0) = some P0L6123S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,6023,4,0) ∨ k = (0,6032,0,0) ∨ k = (0,6032,1,0) ∨ k = (0,6032,2,0) ∨ k = (0,6032,3,0) ∨ k = (0,6032,4,0) ∨ k = (0,6084,2,0) ∨ k = (0,6084,3,0) ∨ k = (0,6084,7,0) ∨ k = (0,6084,8,0) ∨ k = (0,6084,9,0) ∨ k = (0,6094,1,0) ∨ k = (0,6094,3,0) ∨ k = (0,6101,0,0) ∨ k = (0,6123,0,0) ∨ k = (0,6123,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L6023S4O0.box = b := Option.some.inj (sourceP0L6023S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0008.rowP0L6023S4O0 p w inside
  · subst k
    have same : P0L6032S0O0.box = b := Option.some.inj (sourceP0L6032S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0008.rowP0L6032S0O0 p w inside
  · subst k
    have same : P0L6032S1O0.box = b := Option.some.inj (sourceP0L6032S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0008.rowP0L6032S1O0 p w inside
  · subst k
    have same : P0L6032S2O0.box = b := Option.some.inj (sourceP0L6032S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0008.rowP0L6032S2O0 p w inside
  · subst k
    have same : P0L6032S3O0.box = b := Option.some.inj (sourceP0L6032S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0008.rowP0L6032S3O0 p w inside
  · subst k
    have same : P0L6032S4O0.box = b := Option.some.inj (sourceP0L6032S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0008.rowP0L6032S4O0 p w inside
  · subst k
    have same : P0L6084S2O0.box = b := Option.some.inj (sourceP0L6084S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0008.rowP0L6084S2O0 p w inside
  · subst k
    have same : P0L6084S3O0.box = b := Option.some.inj (sourceP0L6084S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0008.rowP0L6084S3O0 p w inside
  · subst k
    have same : P0L6084S7O0.box = b := Option.some.inj (sourceP0L6084S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0008.rowP0L6084S7O0 p w inside
  · subst k
    have same : P0L6084S8O0.box = b := Option.some.inj (sourceP0L6084S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0008.rowP0L6084S8O0 p w inside
  · subst k
    have same : P0L6084S9O0.box = b := Option.some.inj (sourceP0L6084S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0008.rowP0L6084S9O0 p w inside
  · subst k
    have same : P0L6094S1O0.box = b := Option.some.inj (sourceP0L6094S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0008.rowP0L6094S1O0 p w inside
  · subst k
    have same : P0L6094S3O0.box = b := Option.some.inj (sourceP0L6094S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0008.rowP0L6094S3O0 p w inside
  · subst k
    have same : P0L6101S0O0.box = b := Option.some.inj (sourceP0L6101S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0008.rowP0L6101S0O0 p w inside
  · subst k
    have same : P0L6123S0O0.box = b := Option.some.inj (sourceP0L6123S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0008.rowP0L6123S0O0 p w inside
  · subst k
    have same : P0L6123S2O0.box = b := Option.some.inj (sourceP0L6123S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0008.rowP0L6123S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0008
