import Cloud.Route.Crop.AppliedLinksPart0268Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0268Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((268,992,6,0),P268L992S6O0.box),((268,992,7,0),P268L992S7O0.box),((268,992,8,0),P268L992S8O0.box),((268,992,9,0),P268L992S9O0.box),((268,999,0,0),P268L999S0O0.box),((268,999,1,0),P268L999S1O0.box),((268,1904,0,0),P268L1904S0O0.box),((268,1937,0,0),P268L1937S0O0.box),((268,1937,1,0),P268L1937S1O0.box),((268,2009,0,0),P268L2009S0O0.box),((268,2009,1,0),P268L2009S1O0.box),((268,2009,5,0),P268L2009S5O0.box),((268,2009,6,0),P268L2009S6O0.box),((268,2013,0,0),P268L2013S0O0.box),((268,2013,1,0),P268L2013S1O0.box),((268,2013,2,0),P268L2013S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP268L992S6O0 : source (268,992,6,0) = some P268L992S6O0.box := by decide +kernel
theorem sourceP268L992S7O0 : source (268,992,7,0) = some P268L992S7O0.box := by decide +kernel
theorem sourceP268L992S8O0 : source (268,992,8,0) = some P268L992S8O0.box := by decide +kernel
theorem sourceP268L992S9O0 : source (268,992,9,0) = some P268L992S9O0.box := by decide +kernel
theorem sourceP268L999S0O0 : source (268,999,0,0) = some P268L999S0O0.box := by decide +kernel
theorem sourceP268L999S1O0 : source (268,999,1,0) = some P268L999S1O0.box := by decide +kernel
theorem sourceP268L1904S0O0 : source (268,1904,0,0) = some P268L1904S0O0.box := by decide +kernel
theorem sourceP268L1937S0O0 : source (268,1937,0,0) = some P268L1937S0O0.box := by decide +kernel
theorem sourceP268L1937S1O0 : source (268,1937,1,0) = some P268L1937S1O0.box := by decide +kernel
theorem sourceP268L2009S0O0 : source (268,2009,0,0) = some P268L2009S0O0.box := by decide +kernel
theorem sourceP268L2009S1O0 : source (268,2009,1,0) = some P268L2009S1O0.box := by decide +kernel
theorem sourceP268L2009S5O0 : source (268,2009,5,0) = some P268L2009S5O0.box := by decide +kernel
theorem sourceP268L2009S6O0 : source (268,2009,6,0) = some P268L2009S6O0.box := by decide +kernel
theorem sourceP268L2013S0O0 : source (268,2013,0,0) = some P268L2013S0O0.box := by decide +kernel
theorem sourceP268L2013S1O0 : source (268,2013,1,0) = some P268L2013S1O0.box := by decide +kernel
theorem sourceP268L2013S2O0 : source (268,2013,2,0) = some P268L2013S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (268,992,6,0) ∨ k = (268,992,7,0) ∨ k = (268,992,8,0) ∨ k = (268,992,9,0) ∨ k = (268,999,0,0) ∨ k = (268,999,1,0) ∨ k = (268,1904,0,0) ∨ k = (268,1937,0,0) ∨ k = (268,1937,1,0) ∨ k = (268,2009,0,0) ∨ k = (268,2009,1,0) ∨ k = (268,2009,5,0) ∨ k = (268,2009,6,0) ∨ k = (268,2013,0,0) ∨ k = (268,2013,1,0) ∨ k = (268,2013,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0268.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P268L992S6O0.box = b := Option.some.inj (sourceP268L992S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0001.rowP268L992S6O0 p w inside
  · subst k
    have same : P268L992S7O0.box = b := Option.some.inj (sourceP268L992S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0001.rowP268L992S7O0 p w inside
  · subst k
    have same : P268L992S8O0.box = b := Option.some.inj (sourceP268L992S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0001.rowP268L992S8O0 p w inside
  · subst k
    have same : P268L992S9O0.box = b := Option.some.inj (sourceP268L992S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0001.rowP268L992S9O0 p w inside
  · subst k
    have same : P268L999S0O0.box = b := Option.some.inj (sourceP268L999S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0001.rowP268L999S0O0 p w inside
  · subst k
    have same : P268L999S1O0.box = b := Option.some.inj (sourceP268L999S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0001.rowP268L999S1O0 p w inside
  · subst k
    have same : P268L1904S0O0.box = b := Option.some.inj (sourceP268L1904S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0001.rowP268L1904S0O0 p w inside
  · subst k
    have same : P268L1937S0O0.box = b := Option.some.inj (sourceP268L1937S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0001.rowP268L1937S0O0 p w inside
  · subst k
    have same : P268L1937S1O0.box = b := Option.some.inj (sourceP268L1937S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0001.rowP268L1937S1O0 p w inside
  · subst k
    have same : P268L2009S0O0.box = b := Option.some.inj (sourceP268L2009S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0001.rowP268L2009S0O0 p w inside
  · subst k
    have same : P268L2009S1O0.box = b := Option.some.inj (sourceP268L2009S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0001.rowP268L2009S1O0 p w inside
  · subst k
    have same : P268L2009S5O0.box = b := Option.some.inj (sourceP268L2009S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0001.rowP268L2009S5O0 p w inside
  · subst k
    have same : P268L2009S6O0.box = b := Option.some.inj (sourceP268L2009S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0001.rowP268L2009S6O0 p w inside
  · subst k
    have same : P268L2013S0O0.box = b := Option.some.inj (sourceP268L2013S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0001.rowP268L2013S0O0 p w inside
  · subst k
    have same : P268L2013S1O0.box = b := Option.some.inj (sourceP268L2013S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0001.rowP268L2013S1O0 p w inside
  · subst k
    have same : P268L2013S2O0.box = b := Option.some.inj (sourceP268L2013S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0268Block0001.rowP268L2013S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0268Block0001
