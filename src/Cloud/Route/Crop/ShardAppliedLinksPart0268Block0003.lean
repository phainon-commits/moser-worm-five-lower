import Cloud.Route.Crop.AppliedLinksPart0268Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0268Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((268,2059,8,0),P268L2059S8O0.box),((268,2059,15,0),P268L2059S15O0.box),((268,2059,16,0),P268L2059S16O0.box),((268,2059,19,0),P268L2059S19O0.box),((268,2059,20,0),P268L2059S20O0.box),((268,2129,2,0),P268L2129S2O0.box),((268,2182,0,0),P268L2182S0O0.box),((268,2182,1,0),P268L2182S1O0.box),((268,2182,2,0),P268L2182S2O0.box),((268,2182,3,0),P268L2182S3O0.box),((268,2182,4,0),P268L2182S4O0.box),((268,2182,5,0),P268L2182S5O0.box),((268,2182,6,0),P268L2182S6O0.box),((268,2182,7,0),P268L2182S7O0.box),((268,2182,12,0),P268L2182S12O0.box),((268,2182,13,0),P268L2182S13O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP268L2059S8O0 : source (268,2059,8,0) = some P268L2059S8O0.box := by decide +kernel
theorem sourceP268L2059S15O0 : source (268,2059,15,0) = some P268L2059S15O0.box := by decide +kernel
theorem sourceP268L2059S16O0 : source (268,2059,16,0) = some P268L2059S16O0.box := by decide +kernel
theorem sourceP268L2059S19O0 : source (268,2059,19,0) = some P268L2059S19O0.box := by decide +kernel
theorem sourceP268L2059S20O0 : source (268,2059,20,0) = some P268L2059S20O0.box := by decide +kernel
theorem sourceP268L2129S2O0 : source (268,2129,2,0) = some P268L2129S2O0.box := by decide +kernel
theorem sourceP268L2182S0O0 : source (268,2182,0,0) = some P268L2182S0O0.box := by decide +kernel
theorem sourceP268L2182S1O0 : source (268,2182,1,0) = some P268L2182S1O0.box := by decide +kernel
theorem sourceP268L2182S2O0 : source (268,2182,2,0) = some P268L2182S2O0.box := by decide +kernel
theorem sourceP268L2182S3O0 : source (268,2182,3,0) = some P268L2182S3O0.box := by decide +kernel
theorem sourceP268L2182S4O0 : source (268,2182,4,0) = some P268L2182S4O0.box := by decide +kernel
theorem sourceP268L2182S5O0 : source (268,2182,5,0) = some P268L2182S5O0.box := by decide +kernel
theorem sourceP268L2182S6O0 : source (268,2182,6,0) = some P268L2182S6O0.box := by decide +kernel
theorem sourceP268L2182S7O0 : source (268,2182,7,0) = some P268L2182S7O0.box := by decide +kernel
theorem sourceP268L2182S12O0 : source (268,2182,12,0) = some P268L2182S12O0.box := by decide +kernel
theorem sourceP268L2182S13O0 : source (268,2182,13,0) = some P268L2182S13O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (268,2059,8,0) ∨ k = (268,2059,15,0) ∨ k = (268,2059,16,0) ∨ k = (268,2059,19,0) ∨ k = (268,2059,20,0) ∨ k = (268,2129,2,0) ∨ k = (268,2182,0,0) ∨ k = (268,2182,1,0) ∨ k = (268,2182,2,0) ∨ k = (268,2182,3,0) ∨ k = (268,2182,4,0) ∨ k = (268,2182,5,0) ∨ k = (268,2182,6,0) ∨ k = (268,2182,7,0) ∨ k = (268,2182,12,0) ∨ k = (268,2182,13,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0268.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P268L2059S8O0.box = b := Option.some.inj (sourceP268L2059S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0003.rowP268L2059S8O0 p w inside
  · subst k
    have same : P268L2059S15O0.box = b := Option.some.inj (sourceP268L2059S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0003.rowP268L2059S15O0 p w inside
  · subst k
    have same : P268L2059S16O0.box = b := Option.some.inj (sourceP268L2059S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0003.rowP268L2059S16O0 p w inside
  · subst k
    have same : P268L2059S19O0.box = b := Option.some.inj (sourceP268L2059S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0003.rowP268L2059S19O0 p w inside
  · subst k
    have same : P268L2059S20O0.box = b := Option.some.inj (sourceP268L2059S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0003.rowP268L2059S20O0 p w inside
  · subst k
    have same : P268L2129S2O0.box = b := Option.some.inj (sourceP268L2129S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0003.rowP268L2129S2O0 p w inside
  · subst k
    have same : P268L2182S0O0.box = b := Option.some.inj (sourceP268L2182S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0003.rowP268L2182S0O0 p w inside
  · subst k
    have same : P268L2182S1O0.box = b := Option.some.inj (sourceP268L2182S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0003.rowP268L2182S1O0 p w inside
  · subst k
    have same : P268L2182S2O0.box = b := Option.some.inj (sourceP268L2182S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0003.rowP268L2182S2O0 p w inside
  · subst k
    have same : P268L2182S3O0.box = b := Option.some.inj (sourceP268L2182S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0003.rowP268L2182S3O0 p w inside
  · subst k
    have same : P268L2182S4O0.box = b := Option.some.inj (sourceP268L2182S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0003.rowP268L2182S4O0 p w inside
  · subst k
    have same : P268L2182S5O0.box = b := Option.some.inj (sourceP268L2182S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0003.rowP268L2182S5O0 p w inside
  · subst k
    have same : P268L2182S6O0.box = b := Option.some.inj (sourceP268L2182S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0003.rowP268L2182S6O0 p w inside
  · subst k
    have same : P268L2182S7O0.box = b := Option.some.inj (sourceP268L2182S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0003.rowP268L2182S7O0 p w inside
  · subst k
    have same : P268L2182S12O0.box = b := Option.some.inj (sourceP268L2182S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0003.rowP268L2182S12O0 p w inside
  · subst k
    have same : P268L2182S13O0.box = b := Option.some.inj (sourceP268L2182S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0003.rowP268L2182S13O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0268Block0003
