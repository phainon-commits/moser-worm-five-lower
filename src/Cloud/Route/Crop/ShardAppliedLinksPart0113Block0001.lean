import Cloud.Route.Crop.AppliedLinksPart0113Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,56,10,0),P113L56S10O0.box),((113,56,11,0),P113L56S11O0.box),((113,56,13,0),P113L56S13O0.box),((113,59,0,0),P113L59S0O0.box),((113,59,14,0),P113L59S14O0.box),((113,59,17,0),P113L59S17O0.box),((113,59,19,0),P113L59S19O0.box),((113,59,24,0),P113L59S24O0.box),((113,59,26,0),P113L59S26O0.box),((113,62,0,0),P113L62S0O0.box),((113,62,2,0),P113L62S2O0.box),((113,62,4,0),P113L62S4O0.box),((113,66,4,0),P113L66S4O0.box),((113,66,10,0),P113L66S10O0.box),((113,88,0,0),P113L88S0O0.box),((113,88,1,0),P113L88S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L56S10O0 : source (113,56,10,0) = some P113L56S10O0.box := by decide +kernel
theorem sourceP113L56S11O0 : source (113,56,11,0) = some P113L56S11O0.box := by decide +kernel
theorem sourceP113L56S13O0 : source (113,56,13,0) = some P113L56S13O0.box := by decide +kernel
theorem sourceP113L59S0O0 : source (113,59,0,0) = some P113L59S0O0.box := by decide +kernel
theorem sourceP113L59S14O0 : source (113,59,14,0) = some P113L59S14O0.box := by decide +kernel
theorem sourceP113L59S17O0 : source (113,59,17,0) = some P113L59S17O0.box := by decide +kernel
theorem sourceP113L59S19O0 : source (113,59,19,0) = some P113L59S19O0.box := by decide +kernel
theorem sourceP113L59S24O0 : source (113,59,24,0) = some P113L59S24O0.box := by decide +kernel
theorem sourceP113L59S26O0 : source (113,59,26,0) = some P113L59S26O0.box := by decide +kernel
theorem sourceP113L62S0O0 : source (113,62,0,0) = some P113L62S0O0.box := by decide +kernel
theorem sourceP113L62S2O0 : source (113,62,2,0) = some P113L62S2O0.box := by decide +kernel
theorem sourceP113L62S4O0 : source (113,62,4,0) = some P113L62S4O0.box := by decide +kernel
theorem sourceP113L66S4O0 : source (113,66,4,0) = some P113L66S4O0.box := by decide +kernel
theorem sourceP113L66S10O0 : source (113,66,10,0) = some P113L66S10O0.box := by decide +kernel
theorem sourceP113L88S0O0 : source (113,88,0,0) = some P113L88S0O0.box := by decide +kernel
theorem sourceP113L88S1O0 : source (113,88,1,0) = some P113L88S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,56,10,0) ∨ k = (113,56,11,0) ∨ k = (113,56,13,0) ∨ k = (113,59,0,0) ∨ k = (113,59,14,0) ∨ k = (113,59,17,0) ∨ k = (113,59,19,0) ∨ k = (113,59,24,0) ∨ k = (113,59,26,0) ∨ k = (113,62,0,0) ∨ k = (113,62,2,0) ∨ k = (113,62,4,0) ∨ k = (113,66,4,0) ∨ k = (113,66,10,0) ∨ k = (113,88,0,0) ∨ k = (113,88,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L56S10O0.box = b := Option.some.inj (sourceP113L56S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0001.rowP113L56S10O0 p w inside
  · subst k
    have same : P113L56S11O0.box = b := Option.some.inj (sourceP113L56S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0001.rowP113L56S11O0 p w inside
  · subst k
    have same : P113L56S13O0.box = b := Option.some.inj (sourceP113L56S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0001.rowP113L56S13O0 p w inside
  · subst k
    have same : P113L59S0O0.box = b := Option.some.inj (sourceP113L59S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0001.rowP113L59S0O0 p w inside
  · subst k
    have same : P113L59S14O0.box = b := Option.some.inj (sourceP113L59S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0001.rowP113L59S14O0 p w inside
  · subst k
    have same : P113L59S17O0.box = b := Option.some.inj (sourceP113L59S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0001.rowP113L59S17O0 p w inside
  · subst k
    have same : P113L59S19O0.box = b := Option.some.inj (sourceP113L59S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0001.rowP113L59S19O0 p w inside
  · subst k
    have same : P113L59S24O0.box = b := Option.some.inj (sourceP113L59S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0001.rowP113L59S24O0 p w inside
  · subst k
    have same : P113L59S26O0.box = b := Option.some.inj (sourceP113L59S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0001.rowP113L59S26O0 p w inside
  · subst k
    have same : P113L62S0O0.box = b := Option.some.inj (sourceP113L62S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0001.rowP113L62S0O0 p w inside
  · subst k
    have same : P113L62S2O0.box = b := Option.some.inj (sourceP113L62S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0001.rowP113L62S2O0 p w inside
  · subst k
    have same : P113L62S4O0.box = b := Option.some.inj (sourceP113L62S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0001.rowP113L62S4O0 p w inside
  · subst k
    have same : P113L66S4O0.box = b := Option.some.inj (sourceP113L66S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0001.rowP113L66S4O0 p w inside
  · subst k
    have same : P113L66S10O0.box = b := Option.some.inj (sourceP113L66S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0001.rowP113L66S10O0 p w inside
  · subst k
    have same : P113L88S0O0.box = b := Option.some.inj (sourceP113L88S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0001.rowP113L88S0O0 p w inside
  · subst k
    have same : P113L88S1O0.box = b := Option.some.inj (sourceP113L88S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0001.rowP113L88S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0001
