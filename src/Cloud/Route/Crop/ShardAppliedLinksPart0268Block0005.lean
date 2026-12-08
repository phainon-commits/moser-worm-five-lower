import Cloud.Route.Crop.AppliedLinksPart0268Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0268Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((268,2265,6,0),P268L2265S6O0.box),((268,2265,7,0),P268L2265S7O0.box),((268,2265,8,0),P268L2265S8O0.box),((268,2265,10,0),P268L2265S10O0.box),((268,2265,12,0),P268L2265S12O0.box),((268,2269,0,0),P268L2269S0O0.box),((268,2269,1,0),P268L2269S1O0.box),((268,2269,2,0),P268L2269S2O0.box),((268,2273,0,0),P268L2273S0O0.box),((268,2273,1,0),P268L2273S1O0.box),((268,2273,2,0),P268L2273S2O0.box),((268,2489,1,0),P268L2489S1O0.box),((268,2489,2,0),P268L2489S2O0.box),((268,2489,3,0),P268L2489S3O0.box),((268,2852,0,0),P268L2852S0O0.box),((268,2852,1,0),P268L2852S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP268L2265S6O0 : source (268,2265,6,0) = some P268L2265S6O0.box := by decide +kernel
theorem sourceP268L2265S7O0 : source (268,2265,7,0) = some P268L2265S7O0.box := by decide +kernel
theorem sourceP268L2265S8O0 : source (268,2265,8,0) = some P268L2265S8O0.box := by decide +kernel
theorem sourceP268L2265S10O0 : source (268,2265,10,0) = some P268L2265S10O0.box := by decide +kernel
theorem sourceP268L2265S12O0 : source (268,2265,12,0) = some P268L2265S12O0.box := by decide +kernel
theorem sourceP268L2269S0O0 : source (268,2269,0,0) = some P268L2269S0O0.box := by decide +kernel
theorem sourceP268L2269S1O0 : source (268,2269,1,0) = some P268L2269S1O0.box := by decide +kernel
theorem sourceP268L2269S2O0 : source (268,2269,2,0) = some P268L2269S2O0.box := by decide +kernel
theorem sourceP268L2273S0O0 : source (268,2273,0,0) = some P268L2273S0O0.box := by decide +kernel
theorem sourceP268L2273S1O0 : source (268,2273,1,0) = some P268L2273S1O0.box := by decide +kernel
theorem sourceP268L2273S2O0 : source (268,2273,2,0) = some P268L2273S2O0.box := by decide +kernel
theorem sourceP268L2489S1O0 : source (268,2489,1,0) = some P268L2489S1O0.box := by decide +kernel
theorem sourceP268L2489S2O0 : source (268,2489,2,0) = some P268L2489S2O0.box := by decide +kernel
theorem sourceP268L2489S3O0 : source (268,2489,3,0) = some P268L2489S3O0.box := by decide +kernel
theorem sourceP268L2852S0O0 : source (268,2852,0,0) = some P268L2852S0O0.box := by decide +kernel
theorem sourceP268L2852S1O0 : source (268,2852,1,0) = some P268L2852S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (268,2265,6,0) ∨ k = (268,2265,7,0) ∨ k = (268,2265,8,0) ∨ k = (268,2265,10,0) ∨ k = (268,2265,12,0) ∨ k = (268,2269,0,0) ∨ k = (268,2269,1,0) ∨ k = (268,2269,2,0) ∨ k = (268,2273,0,0) ∨ k = (268,2273,1,0) ∨ k = (268,2273,2,0) ∨ k = (268,2489,1,0) ∨ k = (268,2489,2,0) ∨ k = (268,2489,3,0) ∨ k = (268,2852,0,0) ∨ k = (268,2852,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0268.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P268L2265S6O0.box = b := Option.some.inj (sourceP268L2265S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0005.rowP268L2265S6O0 p w inside
  · subst k
    have same : P268L2265S7O0.box = b := Option.some.inj (sourceP268L2265S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0005.rowP268L2265S7O0 p w inside
  · subst k
    have same : P268L2265S8O0.box = b := Option.some.inj (sourceP268L2265S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0005.rowP268L2265S8O0 p w inside
  · subst k
    have same : P268L2265S10O0.box = b := Option.some.inj (sourceP268L2265S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0005.rowP268L2265S10O0 p w inside
  · subst k
    have same : P268L2265S12O0.box = b := Option.some.inj (sourceP268L2265S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0005.rowP268L2265S12O0 p w inside
  · subst k
    have same : P268L2269S0O0.box = b := Option.some.inj (sourceP268L2269S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0005.rowP268L2269S0O0 p w inside
  · subst k
    have same : P268L2269S1O0.box = b := Option.some.inj (sourceP268L2269S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0005.rowP268L2269S1O0 p w inside
  · subst k
    have same : P268L2269S2O0.box = b := Option.some.inj (sourceP268L2269S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0005.rowP268L2269S2O0 p w inside
  · subst k
    have same : P268L2273S0O0.box = b := Option.some.inj (sourceP268L2273S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0005.rowP268L2273S0O0 p w inside
  · subst k
    have same : P268L2273S1O0.box = b := Option.some.inj (sourceP268L2273S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0005.rowP268L2273S1O0 p w inside
  · subst k
    have same : P268L2273S2O0.box = b := Option.some.inj (sourceP268L2273S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0005.rowP268L2273S2O0 p w inside
  · subst k
    have same : P268L2489S1O0.box = b := Option.some.inj (sourceP268L2489S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0005.rowP268L2489S1O0 p w inside
  · subst k
    have same : P268L2489S2O0.box = b := Option.some.inj (sourceP268L2489S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0005.rowP268L2489S2O0 p w inside
  · subst k
    have same : P268L2489S3O0.box = b := Option.some.inj (sourceP268L2489S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0005.rowP268L2489S3O0 p w inside
  · subst k
    have same : P268L2852S0O0.box = b := Option.some.inj (sourceP268L2852S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0005.rowP268L2852S0O0 p w inside
  · subst k
    have same : P268L2852S1O0.box = b := Option.some.inj (sourceP268L2852S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0005.rowP268L2852S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0268Block0005
