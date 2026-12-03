import Cloud.Route.Crop.AppliedLinksPart0334Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0334Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((334,1617,1,0),P334L1617S1O0.box),((334,1669,1,0),P334L1669S1O0.box),((334,1669,2,0),P334L1669S2O0.box),((334,1669,5,0),P334L1669S5O0.box),((334,1669,6,0),P334L1669S6O0.box),((334,1669,7,0),P334L1669S7O0.box),((334,1755,0,0),P334L1755S0O0.box),((334,1756,0,0),P334L1756S0O0.box),((334,1756,1,0),P334L1756S1O0.box),((334,1762,0,0),P334L1762S0O0.box),((334,1762,1,0),P334L1762S1O0.box),((334,1796,1,0),P334L1796S1O0.box),((334,1804,1,0),P334L1804S1O0.box),((334,1814,9,0),P334L1814S9O0.box),((334,1814,10,0),P334L1814S10O0.box),((334,1814,13,0),P334L1814S13O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP334L1617S1O0 : source (334,1617,1,0) = some P334L1617S1O0.box := by decide +kernel
theorem sourceP334L1669S1O0 : source (334,1669,1,0) = some P334L1669S1O0.box := by decide +kernel
theorem sourceP334L1669S2O0 : source (334,1669,2,0) = some P334L1669S2O0.box := by decide +kernel
theorem sourceP334L1669S5O0 : source (334,1669,5,0) = some P334L1669S5O0.box := by decide +kernel
theorem sourceP334L1669S6O0 : source (334,1669,6,0) = some P334L1669S6O0.box := by decide +kernel
theorem sourceP334L1669S7O0 : source (334,1669,7,0) = some P334L1669S7O0.box := by decide +kernel
theorem sourceP334L1755S0O0 : source (334,1755,0,0) = some P334L1755S0O0.box := by decide +kernel
theorem sourceP334L1756S0O0 : source (334,1756,0,0) = some P334L1756S0O0.box := by decide +kernel
theorem sourceP334L1756S1O0 : source (334,1756,1,0) = some P334L1756S1O0.box := by decide +kernel
theorem sourceP334L1762S0O0 : source (334,1762,0,0) = some P334L1762S0O0.box := by decide +kernel
theorem sourceP334L1762S1O0 : source (334,1762,1,0) = some P334L1762S1O0.box := by decide +kernel
theorem sourceP334L1796S1O0 : source (334,1796,1,0) = some P334L1796S1O0.box := by decide +kernel
theorem sourceP334L1804S1O0 : source (334,1804,1,0) = some P334L1804S1O0.box := by decide +kernel
theorem sourceP334L1814S9O0 : source (334,1814,9,0) = some P334L1814S9O0.box := by decide +kernel
theorem sourceP334L1814S10O0 : source (334,1814,10,0) = some P334L1814S10O0.box := by decide +kernel
theorem sourceP334L1814S13O0 : source (334,1814,13,0) = some P334L1814S13O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (334,1617,1,0) ∨ k = (334,1669,1,0) ∨ k = (334,1669,2,0) ∨ k = (334,1669,5,0) ∨ k = (334,1669,6,0) ∨ k = (334,1669,7,0) ∨ k = (334,1755,0,0) ∨ k = (334,1756,0,0) ∨ k = (334,1756,1,0) ∨ k = (334,1762,0,0) ∨ k = (334,1762,1,0) ∨ k = (334,1796,1,0) ∨ k = (334,1804,1,0) ∨ k = (334,1814,9,0) ∨ k = (334,1814,10,0) ∨ k = (334,1814,13,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0334.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P334L1617S1O0.box = b := Option.some.inj (sourceP334L1617S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0005.rowP334L1617S1O0 p w inside
  · subst k
    have same : P334L1669S1O0.box = b := Option.some.inj (sourceP334L1669S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0005.rowP334L1669S1O0 p w inside
  · subst k
    have same : P334L1669S2O0.box = b := Option.some.inj (sourceP334L1669S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0005.rowP334L1669S2O0 p w inside
  · subst k
    have same : P334L1669S5O0.box = b := Option.some.inj (sourceP334L1669S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0005.rowP334L1669S5O0 p w inside
  · subst k
    have same : P334L1669S6O0.box = b := Option.some.inj (sourceP334L1669S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0005.rowP334L1669S6O0 p w inside
  · subst k
    have same : P334L1669S7O0.box = b := Option.some.inj (sourceP334L1669S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0005.rowP334L1669S7O0 p w inside
  · subst k
    have same : P334L1755S0O0.box = b := Option.some.inj (sourceP334L1755S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0005.rowP334L1755S0O0 p w inside
  · subst k
    have same : P334L1756S0O0.box = b := Option.some.inj (sourceP334L1756S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0005.rowP334L1756S0O0 p w inside
  · subst k
    have same : P334L1756S1O0.box = b := Option.some.inj (sourceP334L1756S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0005.rowP334L1756S1O0 p w inside
  · subst k
    have same : P334L1762S0O0.box = b := Option.some.inj (sourceP334L1762S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0005.rowP334L1762S0O0 p w inside
  · subst k
    have same : P334L1762S1O0.box = b := Option.some.inj (sourceP334L1762S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0005.rowP334L1762S1O0 p w inside
  · subst k
    have same : P334L1796S1O0.box = b := Option.some.inj (sourceP334L1796S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0005.rowP334L1796S1O0 p w inside
  · subst k
    have same : P334L1804S1O0.box = b := Option.some.inj (sourceP334L1804S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0005.rowP334L1804S1O0 p w inside
  · subst k
    have same : P334L1814S9O0.box = b := Option.some.inj (sourceP334L1814S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0005.rowP334L1814S9O0 p w inside
  · subst k
    have same : P334L1814S10O0.box = b := Option.some.inj (sourceP334L1814S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0005.rowP334L1814S10O0 p w inside
  · subst k
    have same : P334L1814S13O0.box = b := Option.some.inj (sourceP334L1814S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0005.rowP334L1814S13O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0334Block0005
