import Cloud.Route.Crop.AppliedLinksPart0005Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0005Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((5,73,0,0),P5L73S0O0.box),((5,73,1,0),P5L73S1O0.box),((5,73,2,0),P5L73S2O0.box),((5,73,3,0),P5L73S3O0.box),((5,73,4,0),P5L73S4O0.box),((5,80,0,0),P5L80S0O0.box),((5,80,1,0),P5L80S1O0.box),((5,98,0,0),P5L98S0O0.box),((5,98,1,0),P5L98S1O0.box),((5,98,2,0),P5L98S2O0.box),((5,98,3,0),P5L98S3O0.box),((5,98,4,0),P5L98S4O0.box),((5,98,5,0),P5L98S5O0.box),((5,98,6,0),P5L98S6O0.box),((5,98,7,0),P5L98S7O0.box),((5,98,8,0),P5L98S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP5L73S0O0 : source (5,73,0,0) = some P5L73S0O0.box := by decide +kernel
theorem sourceP5L73S1O0 : source (5,73,1,0) = some P5L73S1O0.box := by decide +kernel
theorem sourceP5L73S2O0 : source (5,73,2,0) = some P5L73S2O0.box := by decide +kernel
theorem sourceP5L73S3O0 : source (5,73,3,0) = some P5L73S3O0.box := by decide +kernel
theorem sourceP5L73S4O0 : source (5,73,4,0) = some P5L73S4O0.box := by decide +kernel
theorem sourceP5L80S0O0 : source (5,80,0,0) = some P5L80S0O0.box := by decide +kernel
theorem sourceP5L80S1O0 : source (5,80,1,0) = some P5L80S1O0.box := by decide +kernel
theorem sourceP5L98S0O0 : source (5,98,0,0) = some P5L98S0O0.box := by decide +kernel
theorem sourceP5L98S1O0 : source (5,98,1,0) = some P5L98S1O0.box := by decide +kernel
theorem sourceP5L98S2O0 : source (5,98,2,0) = some P5L98S2O0.box := by decide +kernel
theorem sourceP5L98S3O0 : source (5,98,3,0) = some P5L98S3O0.box := by decide +kernel
theorem sourceP5L98S4O0 : source (5,98,4,0) = some P5L98S4O0.box := by decide +kernel
theorem sourceP5L98S5O0 : source (5,98,5,0) = some P5L98S5O0.box := by decide +kernel
theorem sourceP5L98S6O0 : source (5,98,6,0) = some P5L98S6O0.box := by decide +kernel
theorem sourceP5L98S7O0 : source (5,98,7,0) = some P5L98S7O0.box := by decide +kernel
theorem sourceP5L98S8O0 : source (5,98,8,0) = some P5L98S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (5,73,0,0) ∨ k = (5,73,1,0) ∨ k = (5,73,2,0) ∨ k = (5,73,3,0) ∨ k = (5,73,4,0) ∨ k = (5,80,0,0) ∨ k = (5,80,1,0) ∨ k = (5,98,0,0) ∨ k = (5,98,1,0) ∨ k = (5,98,2,0) ∨ k = (5,98,3,0) ∨ k = (5,98,4,0) ∨ k = (5,98,5,0) ∨ k = (5,98,6,0) ∨ k = (5,98,7,0) ∨ k = (5,98,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0005.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P5L73S0O0.box = b := Option.some.inj (sourceP5L73S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0005Block0000.rowP5L73S0O0 p w inside
  · subst k
    have same : P5L73S1O0.box = b := Option.some.inj (sourceP5L73S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0005Block0000.rowP5L73S1O0 p w inside
  · subst k
    have same : P5L73S2O0.box = b := Option.some.inj (sourceP5L73S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0005Block0000.rowP5L73S2O0 p w inside
  · subst k
    have same : P5L73S3O0.box = b := Option.some.inj (sourceP5L73S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0005Block0000.rowP5L73S3O0 p w inside
  · subst k
    have same : P5L73S4O0.box = b := Option.some.inj (sourceP5L73S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0005Block0000.rowP5L73S4O0 p w inside
  · subst k
    have same : P5L80S0O0.box = b := Option.some.inj (sourceP5L80S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0005Block0000.rowP5L80S0O0 p w inside
  · subst k
    have same : P5L80S1O0.box = b := Option.some.inj (sourceP5L80S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0005Block0000.rowP5L80S1O0 p w inside
  · subst k
    have same : P5L98S0O0.box = b := Option.some.inj (sourceP5L98S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0005Block0000.rowP5L98S0O0 p w inside
  · subst k
    have same : P5L98S1O0.box = b := Option.some.inj (sourceP5L98S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0005Block0000.rowP5L98S1O0 p w inside
  · subst k
    have same : P5L98S2O0.box = b := Option.some.inj (sourceP5L98S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0005Block0000.rowP5L98S2O0 p w inside
  · subst k
    have same : P5L98S3O0.box = b := Option.some.inj (sourceP5L98S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0005Block0000.rowP5L98S3O0 p w inside
  · subst k
    have same : P5L98S4O0.box = b := Option.some.inj (sourceP5L98S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0005Block0000.rowP5L98S4O0 p w inside
  · subst k
    have same : P5L98S5O0.box = b := Option.some.inj (sourceP5L98S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0005Block0000.rowP5L98S5O0 p w inside
  · subst k
    have same : P5L98S6O0.box = b := Option.some.inj (sourceP5L98S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0005Block0000.rowP5L98S6O0 p w inside
  · subst k
    have same : P5L98S7O0.box = b := Option.some.inj (sourceP5L98S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0005Block0000.rowP5L98S7O0 p w inside
  · subst k
    have same : P5L98S8O0.box = b := Option.some.inj (sourceP5L98S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0005Block0000.rowP5L98S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0005Block0000
