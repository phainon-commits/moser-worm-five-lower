import Cloud.Route.Crop.AppliedLinksPart0268Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0268Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((268,2852,3,0),P268L2852S3O0.box),((268,2852,4,0),P268L2852S4O0.box),((268,2852,5,0),P268L2852S5O0.box),((268,2865,0,0),P268L2865S0O0.box),((268,2865,1,0),P268L2865S1O0.box),((268,2865,2,0),P268L2865S2O0.box),((268,2865,6,0),P268L2865S6O0.box),((268,2865,8,0),P268L2865S8O0.box),((268,2865,9,0),P268L2865S9O0.box),((268,2865,10,0),P268L2865S10O0.box),((268,2881,0,0),P268L2881S0O0.box),((268,2881,1,0),P268L2881S1O0.box),((268,2881,2,0),P268L2881S2O0.box),((268,2881,3,0),P268L2881S3O0.box),((268,2946,0,0),P268L2946S0O0.box),((268,2946,1,0),P268L2946S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP268L2852S3O0 : source (268,2852,3,0) = some P268L2852S3O0.box := by decide +kernel
theorem sourceP268L2852S4O0 : source (268,2852,4,0) = some P268L2852S4O0.box := by decide +kernel
theorem sourceP268L2852S5O0 : source (268,2852,5,0) = some P268L2852S5O0.box := by decide +kernel
theorem sourceP268L2865S0O0 : source (268,2865,0,0) = some P268L2865S0O0.box := by decide +kernel
theorem sourceP268L2865S1O0 : source (268,2865,1,0) = some P268L2865S1O0.box := by decide +kernel
theorem sourceP268L2865S2O0 : source (268,2865,2,0) = some P268L2865S2O0.box := by decide +kernel
theorem sourceP268L2865S6O0 : source (268,2865,6,0) = some P268L2865S6O0.box := by decide +kernel
theorem sourceP268L2865S8O0 : source (268,2865,8,0) = some P268L2865S8O0.box := by decide +kernel
theorem sourceP268L2865S9O0 : source (268,2865,9,0) = some P268L2865S9O0.box := by decide +kernel
theorem sourceP268L2865S10O0 : source (268,2865,10,0) = some P268L2865S10O0.box := by decide +kernel
theorem sourceP268L2881S0O0 : source (268,2881,0,0) = some P268L2881S0O0.box := by decide +kernel
theorem sourceP268L2881S1O0 : source (268,2881,1,0) = some P268L2881S1O0.box := by decide +kernel
theorem sourceP268L2881S2O0 : source (268,2881,2,0) = some P268L2881S2O0.box := by decide +kernel
theorem sourceP268L2881S3O0 : source (268,2881,3,0) = some P268L2881S3O0.box := by decide +kernel
theorem sourceP268L2946S0O0 : source (268,2946,0,0) = some P268L2946S0O0.box := by decide +kernel
theorem sourceP268L2946S1O0 : source (268,2946,1,0) = some P268L2946S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (268,2852,3,0) ∨ k = (268,2852,4,0) ∨ k = (268,2852,5,0) ∨ k = (268,2865,0,0) ∨ k = (268,2865,1,0) ∨ k = (268,2865,2,0) ∨ k = (268,2865,6,0) ∨ k = (268,2865,8,0) ∨ k = (268,2865,9,0) ∨ k = (268,2865,10,0) ∨ k = (268,2881,0,0) ∨ k = (268,2881,1,0) ∨ k = (268,2881,2,0) ∨ k = (268,2881,3,0) ∨ k = (268,2946,0,0) ∨ k = (268,2946,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0268.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P268L2852S3O0.box = b := Option.some.inj (sourceP268L2852S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0006.rowP268L2852S3O0 p w inside
  · subst k
    have same : P268L2852S4O0.box = b := Option.some.inj (sourceP268L2852S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0006.rowP268L2852S4O0 p w inside
  · subst k
    have same : P268L2852S5O0.box = b := Option.some.inj (sourceP268L2852S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0006.rowP268L2852S5O0 p w inside
  · subst k
    have same : P268L2865S0O0.box = b := Option.some.inj (sourceP268L2865S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0006.rowP268L2865S0O0 p w inside
  · subst k
    have same : P268L2865S1O0.box = b := Option.some.inj (sourceP268L2865S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0006.rowP268L2865S1O0 p w inside
  · subst k
    have same : P268L2865S2O0.box = b := Option.some.inj (sourceP268L2865S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0006.rowP268L2865S2O0 p w inside
  · subst k
    have same : P268L2865S6O0.box = b := Option.some.inj (sourceP268L2865S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0006.rowP268L2865S6O0 p w inside
  · subst k
    have same : P268L2865S8O0.box = b := Option.some.inj (sourceP268L2865S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0006.rowP268L2865S8O0 p w inside
  · subst k
    have same : P268L2865S9O0.box = b := Option.some.inj (sourceP268L2865S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0006.rowP268L2865S9O0 p w inside
  · subst k
    have same : P268L2865S10O0.box = b := Option.some.inj (sourceP268L2865S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0006.rowP268L2865S10O0 p w inside
  · subst k
    have same : P268L2881S0O0.box = b := Option.some.inj (sourceP268L2881S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0006.rowP268L2881S0O0 p w inside
  · subst k
    have same : P268L2881S1O0.box = b := Option.some.inj (sourceP268L2881S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0006.rowP268L2881S1O0 p w inside
  · subst k
    have same : P268L2881S2O0.box = b := Option.some.inj (sourceP268L2881S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0006.rowP268L2881S2O0 p w inside
  · subst k
    have same : P268L2881S3O0.box = b := Option.some.inj (sourceP268L2881S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0006.rowP268L2881S3O0 p w inside
  · subst k
    have same : P268L2946S0O0.box = b := Option.some.inj (sourceP268L2946S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0006.rowP268L2946S0O0 p w inside
  · subst k
    have same : P268L2946S1O0.box = b := Option.some.inj (sourceP268L2946S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0006.rowP268L2946S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0268Block0006
