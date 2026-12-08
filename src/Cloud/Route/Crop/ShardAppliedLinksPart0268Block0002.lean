import Cloud.Route.Crop.AppliedLinksPart0268Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0268Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((268,2013,3,0),P268L2013S3O0.box),((268,2013,4,0),P268L2013S4O0.box),((268,2013,5,0),P268L2013S5O0.box),((268,2013,6,0),P268L2013S6O0.box),((268,2013,7,0),P268L2013S7O0.box),((268,2013,8,0),P268L2013S8O0.box),((268,2014,0,0),P268L2014S0O0.box),((268,2014,1,0),P268L2014S1O0.box),((268,2014,6,0),P268L2014S6O0.box),((268,2014,12,0),P268L2014S12O0.box),((268,2059,0,0),P268L2059S0O0.box),((268,2059,1,0),P268L2059S1O0.box),((268,2059,2,0),P268L2059S2O0.box),((268,2059,3,0),P268L2059S3O0.box),((268,2059,4,0),P268L2059S4O0.box),((268,2059,7,0),P268L2059S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP268L2013S3O0 : source (268,2013,3,0) = some P268L2013S3O0.box := by decide +kernel
theorem sourceP268L2013S4O0 : source (268,2013,4,0) = some P268L2013S4O0.box := by decide +kernel
theorem sourceP268L2013S5O0 : source (268,2013,5,0) = some P268L2013S5O0.box := by decide +kernel
theorem sourceP268L2013S6O0 : source (268,2013,6,0) = some P268L2013S6O0.box := by decide +kernel
theorem sourceP268L2013S7O0 : source (268,2013,7,0) = some P268L2013S7O0.box := by decide +kernel
theorem sourceP268L2013S8O0 : source (268,2013,8,0) = some P268L2013S8O0.box := by decide +kernel
theorem sourceP268L2014S0O0 : source (268,2014,0,0) = some P268L2014S0O0.box := by decide +kernel
theorem sourceP268L2014S1O0 : source (268,2014,1,0) = some P268L2014S1O0.box := by decide +kernel
theorem sourceP268L2014S6O0 : source (268,2014,6,0) = some P268L2014S6O0.box := by decide +kernel
theorem sourceP268L2014S12O0 : source (268,2014,12,0) = some P268L2014S12O0.box := by decide +kernel
theorem sourceP268L2059S0O0 : source (268,2059,0,0) = some P268L2059S0O0.box := by decide +kernel
theorem sourceP268L2059S1O0 : source (268,2059,1,0) = some P268L2059S1O0.box := by decide +kernel
theorem sourceP268L2059S2O0 : source (268,2059,2,0) = some P268L2059S2O0.box := by decide +kernel
theorem sourceP268L2059S3O0 : source (268,2059,3,0) = some P268L2059S3O0.box := by decide +kernel
theorem sourceP268L2059S4O0 : source (268,2059,4,0) = some P268L2059S4O0.box := by decide +kernel
theorem sourceP268L2059S7O0 : source (268,2059,7,0) = some P268L2059S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (268,2013,3,0) ∨ k = (268,2013,4,0) ∨ k = (268,2013,5,0) ∨ k = (268,2013,6,0) ∨ k = (268,2013,7,0) ∨ k = (268,2013,8,0) ∨ k = (268,2014,0,0) ∨ k = (268,2014,1,0) ∨ k = (268,2014,6,0) ∨ k = (268,2014,12,0) ∨ k = (268,2059,0,0) ∨ k = (268,2059,1,0) ∨ k = (268,2059,2,0) ∨ k = (268,2059,3,0) ∨ k = (268,2059,4,0) ∨ k = (268,2059,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0268.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P268L2013S3O0.box = b := Option.some.inj (sourceP268L2013S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0002.rowP268L2013S3O0 p w inside
  · subst k
    have same : P268L2013S4O0.box = b := Option.some.inj (sourceP268L2013S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0002.rowP268L2013S4O0 p w inside
  · subst k
    have same : P268L2013S5O0.box = b := Option.some.inj (sourceP268L2013S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0002.rowP268L2013S5O0 p w inside
  · subst k
    have same : P268L2013S6O0.box = b := Option.some.inj (sourceP268L2013S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0002.rowP268L2013S6O0 p w inside
  · subst k
    have same : P268L2013S7O0.box = b := Option.some.inj (sourceP268L2013S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0002.rowP268L2013S7O0 p w inside
  · subst k
    have same : P268L2013S8O0.box = b := Option.some.inj (sourceP268L2013S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0002.rowP268L2013S8O0 p w inside
  · subst k
    have same : P268L2014S0O0.box = b := Option.some.inj (sourceP268L2014S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0002.rowP268L2014S0O0 p w inside
  · subst k
    have same : P268L2014S1O0.box = b := Option.some.inj (sourceP268L2014S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0002.rowP268L2014S1O0 p w inside
  · subst k
    have same : P268L2014S6O0.box = b := Option.some.inj (sourceP268L2014S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0002.rowP268L2014S6O0 p w inside
  · subst k
    have same : P268L2014S12O0.box = b := Option.some.inj (sourceP268L2014S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0002.rowP268L2014S12O0 p w inside
  · subst k
    have same : P268L2059S0O0.box = b := Option.some.inj (sourceP268L2059S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0002.rowP268L2059S0O0 p w inside
  · subst k
    have same : P268L2059S1O0.box = b := Option.some.inj (sourceP268L2059S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0002.rowP268L2059S1O0 p w inside
  · subst k
    have same : P268L2059S2O0.box = b := Option.some.inj (sourceP268L2059S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0002.rowP268L2059S2O0 p w inside
  · subst k
    have same : P268L2059S3O0.box = b := Option.some.inj (sourceP268L2059S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0002.rowP268L2059S3O0 p w inside
  · subst k
    have same : P268L2059S4O0.box = b := Option.some.inj (sourceP268L2059S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0002.rowP268L2059S4O0 p w inside
  · subst k
    have same : P268L2059S7O0.box = b := Option.some.inj (sourceP268L2059S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0002.rowP268L2059S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0268Block0002
