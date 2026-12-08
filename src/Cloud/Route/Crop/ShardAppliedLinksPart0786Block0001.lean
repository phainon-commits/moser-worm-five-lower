import Cloud.Route.Crop.AppliedLinksPart0786Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0786Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((786,831,3,0),P786L831S3O0.box),((786,831,6,0),P786L831S6O0.box),((786,845,6,0),P786L845S6O0.box),((786,858,7,0),P786L858S7O0.box),((786,868,6,0),P786L868S6O0.box),((786,868,7,0),P786L868S7O0.box),((786,1532,7,0),P786L1532S7O0.box),((786,1532,8,0),P786L1532S8O0.box),((786,1532,9,0),P786L1532S9O0.box),((786,1576,3,0),P786L1576S3O0.box),((786,1576,4,0),P786L1576S4O0.box),((786,2014,0,0),P786L2014S0O0.box),((786,2113,0,0),P786L2113S0O0.box),((786,2113,4,0),P786L2113S4O0.box),((786,2113,5,0),P786L2113S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP786L831S3O0 : source (786,831,3,0) = some P786L831S3O0.box := by decide +kernel
theorem sourceP786L831S6O0 : source (786,831,6,0) = some P786L831S6O0.box := by decide +kernel
theorem sourceP786L845S6O0 : source (786,845,6,0) = some P786L845S6O0.box := by decide +kernel
theorem sourceP786L858S7O0 : source (786,858,7,0) = some P786L858S7O0.box := by decide +kernel
theorem sourceP786L868S6O0 : source (786,868,6,0) = some P786L868S6O0.box := by decide +kernel
theorem sourceP786L868S7O0 : source (786,868,7,0) = some P786L868S7O0.box := by decide +kernel
theorem sourceP786L1532S7O0 : source (786,1532,7,0) = some P786L1532S7O0.box := by decide +kernel
theorem sourceP786L1532S8O0 : source (786,1532,8,0) = some P786L1532S8O0.box := by decide +kernel
theorem sourceP786L1532S9O0 : source (786,1532,9,0) = some P786L1532S9O0.box := by decide +kernel
theorem sourceP786L1576S3O0 : source (786,1576,3,0) = some P786L1576S3O0.box := by decide +kernel
theorem sourceP786L1576S4O0 : source (786,1576,4,0) = some P786L1576S4O0.box := by decide +kernel
theorem sourceP786L2014S0O0 : source (786,2014,0,0) = some P786L2014S0O0.box := by decide +kernel
theorem sourceP786L2113S0O0 : source (786,2113,0,0) = some P786L2113S0O0.box := by decide +kernel
theorem sourceP786L2113S4O0 : source (786,2113,4,0) = some P786L2113S4O0.box := by decide +kernel
theorem sourceP786L2113S5O0 : source (786,2113,5,0) = some P786L2113S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (786,831,3,0) ∨ k = (786,831,6,0) ∨ k = (786,845,6,0) ∨ k = (786,858,7,0) ∨ k = (786,868,6,0) ∨ k = (786,868,7,0) ∨ k = (786,1532,7,0) ∨ k = (786,1532,8,0) ∨ k = (786,1532,9,0) ∨ k = (786,1576,3,0) ∨ k = (786,1576,4,0) ∨ k = (786,2014,0,0) ∨ k = (786,2113,0,0) ∨ k = (786,2113,4,0) ∨ k = (786,2113,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0786.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14
  · subst k
    have same : P786L831S3O0.box = b := Option.some.inj (sourceP786L831S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0001.rowP786L831S3O0 p w inside
  · subst k
    have same : P786L831S6O0.box = b := Option.some.inj (sourceP786L831S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0001.rowP786L831S6O0 p w inside
  · subst k
    have same : P786L845S6O0.box = b := Option.some.inj (sourceP786L845S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0001.rowP786L845S6O0 p w inside
  · subst k
    have same : P786L858S7O0.box = b := Option.some.inj (sourceP786L858S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0001.rowP786L858S7O0 p w inside
  · subst k
    have same : P786L868S6O0.box = b := Option.some.inj (sourceP786L868S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0001.rowP786L868S6O0 p w inside
  · subst k
    have same : P786L868S7O0.box = b := Option.some.inj (sourceP786L868S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0001.rowP786L868S7O0 p w inside
  · subst k
    have same : P786L1532S7O0.box = b := Option.some.inj (sourceP786L1532S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0001.rowP786L1532S7O0 p w inside
  · subst k
    have same : P786L1532S8O0.box = b := Option.some.inj (sourceP786L1532S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0001.rowP786L1532S8O0 p w inside
  · subst k
    have same : P786L1532S9O0.box = b := Option.some.inj (sourceP786L1532S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0001.rowP786L1532S9O0 p w inside
  · subst k
    have same : P786L1576S3O0.box = b := Option.some.inj (sourceP786L1576S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0001.rowP786L1576S3O0 p w inside
  · subst k
    have same : P786L1576S4O0.box = b := Option.some.inj (sourceP786L1576S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0001.rowP786L1576S4O0 p w inside
  · subst k
    have same : P786L2014S0O0.box = b := Option.some.inj (sourceP786L2014S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0001.rowP786L2014S0O0 p w inside
  · subst k
    have same : P786L2113S0O0.box = b := Option.some.inj (sourceP786L2113S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0001.rowP786L2113S0O0 p w inside
  · subst k
    have same : P786L2113S4O0.box = b := Option.some.inj (sourceP786L2113S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0001.rowP786L2113S4O0 p w inside
  · subst k
    have same : P786L2113S5O0.box = b := Option.some.inj (sourceP786L2113S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0786Block0001.rowP786L2113S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0786Block0001
