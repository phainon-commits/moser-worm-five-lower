import Cloud.Route.Crop.AppliedLinksPart0515Block0013
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((515,1854,6,0),P515L1854S6O0.box),((515,1854,7,0),P515L1854S7O0.box),((515,1854,8,0),P515L1854S8O0.box),((515,1854,9,0),P515L1854S9O0.box),((515,1854,10,0),P515L1854S10O0.box),((515,1854,11,0),P515L1854S11O0.box),((515,1854,12,0),P515L1854S12O0.box),((515,1854,14,0),P515L1854S14O0.box),((515,1854,16,0),P515L1854S16O0.box),((515,1856,0,0),P515L1856S0O0.box),((515,1857,0,0),P515L1857S0O0.box),((515,1857,1,0),P515L1857S1O0.box),((515,1857,2,0),P515L1857S2O0.box),((515,1877,5,0),P515L1877S5O0.box),((515,1921,0,0),P515L1921S0O0.box),((515,1922,2,0),P515L1922S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP515L1854S6O0 : source (515,1854,6,0) = some P515L1854S6O0.box := by decide +kernel
theorem sourceP515L1854S7O0 : source (515,1854,7,0) = some P515L1854S7O0.box := by decide +kernel
theorem sourceP515L1854S8O0 : source (515,1854,8,0) = some P515L1854S8O0.box := by decide +kernel
theorem sourceP515L1854S9O0 : source (515,1854,9,0) = some P515L1854S9O0.box := by decide +kernel
theorem sourceP515L1854S10O0 : source (515,1854,10,0) = some P515L1854S10O0.box := by decide +kernel
theorem sourceP515L1854S11O0 : source (515,1854,11,0) = some P515L1854S11O0.box := by decide +kernel
theorem sourceP515L1854S12O0 : source (515,1854,12,0) = some P515L1854S12O0.box := by decide +kernel
theorem sourceP515L1854S14O0 : source (515,1854,14,0) = some P515L1854S14O0.box := by decide +kernel
theorem sourceP515L1854S16O0 : source (515,1854,16,0) = some P515L1854S16O0.box := by decide +kernel
theorem sourceP515L1856S0O0 : source (515,1856,0,0) = some P515L1856S0O0.box := by decide +kernel
theorem sourceP515L1857S0O0 : source (515,1857,0,0) = some P515L1857S0O0.box := by decide +kernel
theorem sourceP515L1857S1O0 : source (515,1857,1,0) = some P515L1857S1O0.box := by decide +kernel
theorem sourceP515L1857S2O0 : source (515,1857,2,0) = some P515L1857S2O0.box := by decide +kernel
theorem sourceP515L1877S5O0 : source (515,1877,5,0) = some P515L1877S5O0.box := by decide +kernel
theorem sourceP515L1921S0O0 : source (515,1921,0,0) = some P515L1921S0O0.box := by decide +kernel
theorem sourceP515L1922S2O0 : source (515,1922,2,0) = some P515L1922S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (515,1854,6,0) ∨ k = (515,1854,7,0) ∨ k = (515,1854,8,0) ∨ k = (515,1854,9,0) ∨ k = (515,1854,10,0) ∨ k = (515,1854,11,0) ∨ k = (515,1854,12,0) ∨ k = (515,1854,14,0) ∨ k = (515,1854,16,0) ∨ k = (515,1856,0,0) ∨ k = (515,1857,0,0) ∨ k = (515,1857,1,0) ∨ k = (515,1857,2,0) ∨ k = (515,1877,5,0) ∨ k = (515,1921,0,0) ∨ k = (515,1922,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0515.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P515L1854S6O0.box = b := Option.some.inj (sourceP515L1854S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0013.rowP515L1854S6O0 p w inside
  · subst k
    have same : P515L1854S7O0.box = b := Option.some.inj (sourceP515L1854S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0013.rowP515L1854S7O0 p w inside
  · subst k
    have same : P515L1854S8O0.box = b := Option.some.inj (sourceP515L1854S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0013.rowP515L1854S8O0 p w inside
  · subst k
    have same : P515L1854S9O0.box = b := Option.some.inj (sourceP515L1854S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0013.rowP515L1854S9O0 p w inside
  · subst k
    have same : P515L1854S10O0.box = b := Option.some.inj (sourceP515L1854S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0013.rowP515L1854S10O0 p w inside
  · subst k
    have same : P515L1854S11O0.box = b := Option.some.inj (sourceP515L1854S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0013.rowP515L1854S11O0 p w inside
  · subst k
    have same : P515L1854S12O0.box = b := Option.some.inj (sourceP515L1854S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0013.rowP515L1854S12O0 p w inside
  · subst k
    have same : P515L1854S14O0.box = b := Option.some.inj (sourceP515L1854S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0013.rowP515L1854S14O0 p w inside
  · subst k
    have same : P515L1854S16O0.box = b := Option.some.inj (sourceP515L1854S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0013.rowP515L1854S16O0 p w inside
  · subst k
    have same : P515L1856S0O0.box = b := Option.some.inj (sourceP515L1856S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0013.rowP515L1856S0O0 p w inside
  · subst k
    have same : P515L1857S0O0.box = b := Option.some.inj (sourceP515L1857S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0013.rowP515L1857S0O0 p w inside
  · subst k
    have same : P515L1857S1O0.box = b := Option.some.inj (sourceP515L1857S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0013.rowP515L1857S1O0 p w inside
  · subst k
    have same : P515L1857S2O0.box = b := Option.some.inj (sourceP515L1857S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0013.rowP515L1857S2O0 p w inside
  · subst k
    have same : P515L1877S5O0.box = b := Option.some.inj (sourceP515L1877S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0013.rowP515L1877S5O0 p w inside
  · subst k
    have same : P515L1921S0O0.box = b := Option.some.inj (sourceP515L1921S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0013.rowP515L1921S0O0 p w inside
  · subst k
    have same : P515L1922S2O0.box = b := Option.some.inj (sourceP515L1922S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0013.rowP515L1922S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0013
