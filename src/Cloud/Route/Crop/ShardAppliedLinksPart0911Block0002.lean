import Cloud.Route.Crop.AppliedLinksPart0911Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0911Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((911,2535,5,0),P911L2535S5O0.box),((911,2671,0,0),P911L2671S0O0.box),((911,2671,4,0),P911L2671S4O0.box),((911,2672,1,0),P911L2672S1O0.box),((911,2672,9,0),P911L2672S9O0.box),((911,2672,10,0),P911L2672S10O0.box),((911,2784,0,0),P911L2784S0O0.box),((911,2784,1,0),P911L2784S1O0.box),((911,2784,2,0),P911L2784S2O0.box),((911,2878,0,0),P911L2878S0O0.box),((911,3063,0,0),P911L3063S0O0.box),((911,3063,1,0),P911L3063S1O0.box),((911,3063,2,0),P911L3063S2O0.box),((911,3063,3,0),P911L3063S3O0.box),((911,3063,4,0),P911L3063S4O0.box),((911,3063,5,0),P911L3063S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP911L2535S5O0 : source (911,2535,5,0) = some P911L2535S5O0.box := by decide +kernel
theorem sourceP911L2671S0O0 : source (911,2671,0,0) = some P911L2671S0O0.box := by decide +kernel
theorem sourceP911L2671S4O0 : source (911,2671,4,0) = some P911L2671S4O0.box := by decide +kernel
theorem sourceP911L2672S1O0 : source (911,2672,1,0) = some P911L2672S1O0.box := by decide +kernel
theorem sourceP911L2672S9O0 : source (911,2672,9,0) = some P911L2672S9O0.box := by decide +kernel
theorem sourceP911L2672S10O0 : source (911,2672,10,0) = some P911L2672S10O0.box := by decide +kernel
theorem sourceP911L2784S0O0 : source (911,2784,0,0) = some P911L2784S0O0.box := by decide +kernel
theorem sourceP911L2784S1O0 : source (911,2784,1,0) = some P911L2784S1O0.box := by decide +kernel
theorem sourceP911L2784S2O0 : source (911,2784,2,0) = some P911L2784S2O0.box := by decide +kernel
theorem sourceP911L2878S0O0 : source (911,2878,0,0) = some P911L2878S0O0.box := by decide +kernel
theorem sourceP911L3063S0O0 : source (911,3063,0,0) = some P911L3063S0O0.box := by decide +kernel
theorem sourceP911L3063S1O0 : source (911,3063,1,0) = some P911L3063S1O0.box := by decide +kernel
theorem sourceP911L3063S2O0 : source (911,3063,2,0) = some P911L3063S2O0.box := by decide +kernel
theorem sourceP911L3063S3O0 : source (911,3063,3,0) = some P911L3063S3O0.box := by decide +kernel
theorem sourceP911L3063S4O0 : source (911,3063,4,0) = some P911L3063S4O0.box := by decide +kernel
theorem sourceP911L3063S5O0 : source (911,3063,5,0) = some P911L3063S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (911,2535,5,0) ∨ k = (911,2671,0,0) ∨ k = (911,2671,4,0) ∨ k = (911,2672,1,0) ∨ k = (911,2672,9,0) ∨ k = (911,2672,10,0) ∨ k = (911,2784,0,0) ∨ k = (911,2784,1,0) ∨ k = (911,2784,2,0) ∨ k = (911,2878,0,0) ∨ k = (911,3063,0,0) ∨ k = (911,3063,1,0) ∨ k = (911,3063,2,0) ∨ k = (911,3063,3,0) ∨ k = (911,3063,4,0) ∨ k = (911,3063,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0911.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P911L2535S5O0.box = b := Option.some.inj (sourceP911L2535S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0002.rowP911L2535S5O0 p w inside
  · subst k
    have same : P911L2671S0O0.box = b := Option.some.inj (sourceP911L2671S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0002.rowP911L2671S0O0 p w inside
  · subst k
    have same : P911L2671S4O0.box = b := Option.some.inj (sourceP911L2671S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0002.rowP911L2671S4O0 p w inside
  · subst k
    have same : P911L2672S1O0.box = b := Option.some.inj (sourceP911L2672S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0002.rowP911L2672S1O0 p w inside
  · subst k
    have same : P911L2672S9O0.box = b := Option.some.inj (sourceP911L2672S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0002.rowP911L2672S9O0 p w inside
  · subst k
    have same : P911L2672S10O0.box = b := Option.some.inj (sourceP911L2672S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0002.rowP911L2672S10O0 p w inside
  · subst k
    have same : P911L2784S0O0.box = b := Option.some.inj (sourceP911L2784S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0002.rowP911L2784S0O0 p w inside
  · subst k
    have same : P911L2784S1O0.box = b := Option.some.inj (sourceP911L2784S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0002.rowP911L2784S1O0 p w inside
  · subst k
    have same : P911L2784S2O0.box = b := Option.some.inj (sourceP911L2784S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0002.rowP911L2784S2O0 p w inside
  · subst k
    have same : P911L2878S0O0.box = b := Option.some.inj (sourceP911L2878S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0002.rowP911L2878S0O0 p w inside
  · subst k
    have same : P911L3063S0O0.box = b := Option.some.inj (sourceP911L3063S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0002.rowP911L3063S0O0 p w inside
  · subst k
    have same : P911L3063S1O0.box = b := Option.some.inj (sourceP911L3063S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0002.rowP911L3063S1O0 p w inside
  · subst k
    have same : P911L3063S2O0.box = b := Option.some.inj (sourceP911L3063S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0002.rowP911L3063S2O0 p w inside
  · subst k
    have same : P911L3063S3O0.box = b := Option.some.inj (sourceP911L3063S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0002.rowP911L3063S3O0 p w inside
  · subst k
    have same : P911L3063S4O0.box = b := Option.some.inj (sourceP911L3063S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0002.rowP911L3063S4O0 p w inside
  · subst k
    have same : P911L3063S5O0.box = b := Option.some.inj (sourceP911L3063S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0002.rowP911L3063S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0911Block0002
