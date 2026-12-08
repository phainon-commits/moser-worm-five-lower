import Cloud.Route.Crop.AppliedLinksPart0783Block0040
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0040
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,4890,8,0),P783L4890S8O0.box),((783,4890,9,0),P783L4890S9O0.box),((783,4890,11,0),P783L4890S11O0.box),((783,4890,12,0),P783L4890S12O0.box),((783,4890,13,0),P783L4890S13O0.box),((783,4890,14,0),P783L4890S14O0.box),((783,4890,17,0),P783L4890S17O0.box),((783,4890,18,0),P783L4890S18O0.box),((783,4890,23,0),P783L4890S23O0.box),((783,4890,24,0),P783L4890S24O0.box),((783,4890,29,0),P783L4890S29O0.box),((783,4903,0,0),P783L4903S0O0.box),((783,4903,1,0),P783L4903S1O0.box),((783,4948,0,0),P783L4948S0O0.box),((783,4948,1,0),P783L4948S1O0.box),((783,4948,2,0),P783L4948S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L4890S8O0 : source (783,4890,8,0) = some P783L4890S8O0.box := by decide +kernel
theorem sourceP783L4890S9O0 : source (783,4890,9,0) = some P783L4890S9O0.box := by decide +kernel
theorem sourceP783L4890S11O0 : source (783,4890,11,0) = some P783L4890S11O0.box := by decide +kernel
theorem sourceP783L4890S12O0 : source (783,4890,12,0) = some P783L4890S12O0.box := by decide +kernel
theorem sourceP783L4890S13O0 : source (783,4890,13,0) = some P783L4890S13O0.box := by decide +kernel
theorem sourceP783L4890S14O0 : source (783,4890,14,0) = some P783L4890S14O0.box := by decide +kernel
theorem sourceP783L4890S17O0 : source (783,4890,17,0) = some P783L4890S17O0.box := by decide +kernel
theorem sourceP783L4890S18O0 : source (783,4890,18,0) = some P783L4890S18O0.box := by decide +kernel
theorem sourceP783L4890S23O0 : source (783,4890,23,0) = some P783L4890S23O0.box := by decide +kernel
theorem sourceP783L4890S24O0 : source (783,4890,24,0) = some P783L4890S24O0.box := by decide +kernel
theorem sourceP783L4890S29O0 : source (783,4890,29,0) = some P783L4890S29O0.box := by decide +kernel
theorem sourceP783L4903S0O0 : source (783,4903,0,0) = some P783L4903S0O0.box := by decide +kernel
theorem sourceP783L4903S1O0 : source (783,4903,1,0) = some P783L4903S1O0.box := by decide +kernel
theorem sourceP783L4948S0O0 : source (783,4948,0,0) = some P783L4948S0O0.box := by decide +kernel
theorem sourceP783L4948S1O0 : source (783,4948,1,0) = some P783L4948S1O0.box := by decide +kernel
theorem sourceP783L4948S2O0 : source (783,4948,2,0) = some P783L4948S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,4890,8,0) ∨ k = (783,4890,9,0) ∨ k = (783,4890,11,0) ∨ k = (783,4890,12,0) ∨ k = (783,4890,13,0) ∨ k = (783,4890,14,0) ∨ k = (783,4890,17,0) ∨ k = (783,4890,18,0) ∨ k = (783,4890,23,0) ∨ k = (783,4890,24,0) ∨ k = (783,4890,29,0) ∨ k = (783,4903,0,0) ∨ k = (783,4903,1,0) ∨ k = (783,4948,0,0) ∨ k = (783,4948,1,0) ∨ k = (783,4948,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L4890S8O0.box = b := Option.some.inj (sourceP783L4890S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0040.rowP783L4890S8O0 p w inside
  · subst k
    have same : P783L4890S9O0.box = b := Option.some.inj (sourceP783L4890S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0040.rowP783L4890S9O0 p w inside
  · subst k
    have same : P783L4890S11O0.box = b := Option.some.inj (sourceP783L4890S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0040.rowP783L4890S11O0 p w inside
  · subst k
    have same : P783L4890S12O0.box = b := Option.some.inj (sourceP783L4890S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0040.rowP783L4890S12O0 p w inside
  · subst k
    have same : P783L4890S13O0.box = b := Option.some.inj (sourceP783L4890S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0040.rowP783L4890S13O0 p w inside
  · subst k
    have same : P783L4890S14O0.box = b := Option.some.inj (sourceP783L4890S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0040.rowP783L4890S14O0 p w inside
  · subst k
    have same : P783L4890S17O0.box = b := Option.some.inj (sourceP783L4890S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0040.rowP783L4890S17O0 p w inside
  · subst k
    have same : P783L4890S18O0.box = b := Option.some.inj (sourceP783L4890S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0040.rowP783L4890S18O0 p w inside
  · subst k
    have same : P783L4890S23O0.box = b := Option.some.inj (sourceP783L4890S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0040.rowP783L4890S23O0 p w inside
  · subst k
    have same : P783L4890S24O0.box = b := Option.some.inj (sourceP783L4890S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0040.rowP783L4890S24O0 p w inside
  · subst k
    have same : P783L4890S29O0.box = b := Option.some.inj (sourceP783L4890S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0040.rowP783L4890S29O0 p w inside
  · subst k
    have same : P783L4903S0O0.box = b := Option.some.inj (sourceP783L4903S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0040.rowP783L4903S0O0 p w inside
  · subst k
    have same : P783L4903S1O0.box = b := Option.some.inj (sourceP783L4903S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0040.rowP783L4903S1O0 p w inside
  · subst k
    have same : P783L4948S0O0.box = b := Option.some.inj (sourceP783L4948S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0040.rowP783L4948S0O0 p w inside
  · subst k
    have same : P783L4948S1O0.box = b := Option.some.inj (sourceP783L4948S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0040.rowP783L4948S1O0 p w inside
  · subst k
    have same : P783L4948S2O0.box = b := Option.some.inj (sourceP783L4948S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0040.rowP783L4948S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0040
