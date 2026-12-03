import Cloud.Route.Crop.AppliedLinksPart0753Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0753Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((753,298,15,0),P753L298S15O0.box),((753,298,16,0),P753L298S16O0.box),((753,298,17,0),P753L298S17O0.box),((753,298,18,0),P753L298S18O0.box),((753,298,19,0),P753L298S19O0.box),((753,298,20,0),P753L298S20O0.box),((753,298,21,0),P753L298S21O0.box),((753,298,22,0),P753L298S22O0.box),((753,298,23,0),P753L298S23O0.box),((753,298,24,0),P753L298S24O0.box),((753,298,25,0),P753L298S25O0.box),((753,298,26,0),P753L298S26O0.box),((753,298,27,0),P753L298S27O0.box),((753,403,0,0),P753L403S0O0.box),((753,403,1,0),P753L403S1O0.box),((753,403,2,0),P753L403S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP753L298S15O0 : source (753,298,15,0) = some P753L298S15O0.box := by decide +kernel
theorem sourceP753L298S16O0 : source (753,298,16,0) = some P753L298S16O0.box := by decide +kernel
theorem sourceP753L298S17O0 : source (753,298,17,0) = some P753L298S17O0.box := by decide +kernel
theorem sourceP753L298S18O0 : source (753,298,18,0) = some P753L298S18O0.box := by decide +kernel
theorem sourceP753L298S19O0 : source (753,298,19,0) = some P753L298S19O0.box := by decide +kernel
theorem sourceP753L298S20O0 : source (753,298,20,0) = some P753L298S20O0.box := by decide +kernel
theorem sourceP753L298S21O0 : source (753,298,21,0) = some P753L298S21O0.box := by decide +kernel
theorem sourceP753L298S22O0 : source (753,298,22,0) = some P753L298S22O0.box := by decide +kernel
theorem sourceP753L298S23O0 : source (753,298,23,0) = some P753L298S23O0.box := by decide +kernel
theorem sourceP753L298S24O0 : source (753,298,24,0) = some P753L298S24O0.box := by decide +kernel
theorem sourceP753L298S25O0 : source (753,298,25,0) = some P753L298S25O0.box := by decide +kernel
theorem sourceP753L298S26O0 : source (753,298,26,0) = some P753L298S26O0.box := by decide +kernel
theorem sourceP753L298S27O0 : source (753,298,27,0) = some P753L298S27O0.box := by decide +kernel
theorem sourceP753L403S0O0 : source (753,403,0,0) = some P753L403S0O0.box := by decide +kernel
theorem sourceP753L403S1O0 : source (753,403,1,0) = some P753L403S1O0.box := by decide +kernel
theorem sourceP753L403S2O0 : source (753,403,2,0) = some P753L403S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (753,298,15,0) ∨ k = (753,298,16,0) ∨ k = (753,298,17,0) ∨ k = (753,298,18,0) ∨ k = (753,298,19,0) ∨ k = (753,298,20,0) ∨ k = (753,298,21,0) ∨ k = (753,298,22,0) ∨ k = (753,298,23,0) ∨ k = (753,298,24,0) ∨ k = (753,298,25,0) ∨ k = (753,298,26,0) ∨ k = (753,298,27,0) ∨ k = (753,403,0,0) ∨ k = (753,403,1,0) ∨ k = (753,403,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0753.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P753L298S15O0.box = b := Option.some.inj (sourceP753L298S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0002.rowP753L298S15O0 p w inside
  · subst k
    have same : P753L298S16O0.box = b := Option.some.inj (sourceP753L298S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0002.rowP753L298S16O0 p w inside
  · subst k
    have same : P753L298S17O0.box = b := Option.some.inj (sourceP753L298S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0002.rowP753L298S17O0 p w inside
  · subst k
    have same : P753L298S18O0.box = b := Option.some.inj (sourceP753L298S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0002.rowP753L298S18O0 p w inside
  · subst k
    have same : P753L298S19O0.box = b := Option.some.inj (sourceP753L298S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0002.rowP753L298S19O0 p w inside
  · subst k
    have same : P753L298S20O0.box = b := Option.some.inj (sourceP753L298S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0002.rowP753L298S20O0 p w inside
  · subst k
    have same : P753L298S21O0.box = b := Option.some.inj (sourceP753L298S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0002.rowP753L298S21O0 p w inside
  · subst k
    have same : P753L298S22O0.box = b := Option.some.inj (sourceP753L298S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0002.rowP753L298S22O0 p w inside
  · subst k
    have same : P753L298S23O0.box = b := Option.some.inj (sourceP753L298S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0002.rowP753L298S23O0 p w inside
  · subst k
    have same : P753L298S24O0.box = b := Option.some.inj (sourceP753L298S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0002.rowP753L298S24O0 p w inside
  · subst k
    have same : P753L298S25O0.box = b := Option.some.inj (sourceP753L298S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0002.rowP753L298S25O0 p w inside
  · subst k
    have same : P753L298S26O0.box = b := Option.some.inj (sourceP753L298S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0002.rowP753L298S26O0 p w inside
  · subst k
    have same : P753L298S27O0.box = b := Option.some.inj (sourceP753L298S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0002.rowP753L298S27O0 p w inside
  · subst k
    have same : P753L403S0O0.box = b := Option.some.inj (sourceP753L403S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0002.rowP753L403S0O0 p w inside
  · subst k
    have same : P753L403S1O0.box = b := Option.some.inj (sourceP753L403S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0002.rowP753L403S1O0 p w inside
  · subst k
    have same : P753L403S2O0.box = b := Option.some.inj (sourceP753L403S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0002.rowP753L403S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0753Block0002
