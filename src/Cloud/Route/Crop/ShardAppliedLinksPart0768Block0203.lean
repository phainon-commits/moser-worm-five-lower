import Cloud.Route.Crop.AppliedLinksPart0768Block0203
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0203
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,29754,15,0),P768L29754S15O0.box),((768,29754,16,0),P768L29754S16O0.box),((768,29764,4,0),P768L29764S4O0.box),((768,29764,11,0),P768L29764S11O0.box),((768,29764,12,0),P768L29764S12O0.box),((768,29767,6,0),P768L29767S6O0.box),((768,29767,11,0),P768L29767S11O0.box),((768,29767,15,0),P768L29767S15O0.box),((768,29768,12,0),P768L29768S12O0.box),((768,29771,1,0),P768L29771S1O0.box),((768,29771,10,0),P768L29771S10O0.box),((768,29771,12,0),P768L29771S12O0.box),((768,29771,13,0),P768L29771S13O0.box),((768,29771,17,0),P768L29771S17O0.box),((768,29771,18,0),P768L29771S18O0.box),((768,29776,1,0),P768L29776S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L29754S15O0 : source (768,29754,15,0) = some P768L29754S15O0.box := by decide +kernel
theorem sourceP768L29754S16O0 : source (768,29754,16,0) = some P768L29754S16O0.box := by decide +kernel
theorem sourceP768L29764S4O0 : source (768,29764,4,0) = some P768L29764S4O0.box := by decide +kernel
theorem sourceP768L29764S11O0 : source (768,29764,11,0) = some P768L29764S11O0.box := by decide +kernel
theorem sourceP768L29764S12O0 : source (768,29764,12,0) = some P768L29764S12O0.box := by decide +kernel
theorem sourceP768L29767S6O0 : source (768,29767,6,0) = some P768L29767S6O0.box := by decide +kernel
theorem sourceP768L29767S11O0 : source (768,29767,11,0) = some P768L29767S11O0.box := by decide +kernel
theorem sourceP768L29767S15O0 : source (768,29767,15,0) = some P768L29767S15O0.box := by decide +kernel
theorem sourceP768L29768S12O0 : source (768,29768,12,0) = some P768L29768S12O0.box := by decide +kernel
theorem sourceP768L29771S1O0 : source (768,29771,1,0) = some P768L29771S1O0.box := by decide +kernel
theorem sourceP768L29771S10O0 : source (768,29771,10,0) = some P768L29771S10O0.box := by decide +kernel
theorem sourceP768L29771S12O0 : source (768,29771,12,0) = some P768L29771S12O0.box := by decide +kernel
theorem sourceP768L29771S13O0 : source (768,29771,13,0) = some P768L29771S13O0.box := by decide +kernel
theorem sourceP768L29771S17O0 : source (768,29771,17,0) = some P768L29771S17O0.box := by decide +kernel
theorem sourceP768L29771S18O0 : source (768,29771,18,0) = some P768L29771S18O0.box := by decide +kernel
theorem sourceP768L29776S1O0 : source (768,29776,1,0) = some P768L29776S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,29754,15,0) ∨ k = (768,29754,16,0) ∨ k = (768,29764,4,0) ∨ k = (768,29764,11,0) ∨ k = (768,29764,12,0) ∨ k = (768,29767,6,0) ∨ k = (768,29767,11,0) ∨ k = (768,29767,15,0) ∨ k = (768,29768,12,0) ∨ k = (768,29771,1,0) ∨ k = (768,29771,10,0) ∨ k = (768,29771,12,0) ∨ k = (768,29771,13,0) ∨ k = (768,29771,17,0) ∨ k = (768,29771,18,0) ∨ k = (768,29776,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L29754S15O0.box = b := Option.some.inj (sourceP768L29754S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0203.rowP768L29754S15O0 p w inside
  · subst k
    have same : P768L29754S16O0.box = b := Option.some.inj (sourceP768L29754S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0203.rowP768L29754S16O0 p w inside
  · subst k
    have same : P768L29764S4O0.box = b := Option.some.inj (sourceP768L29764S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0203.rowP768L29764S4O0 p w inside
  · subst k
    have same : P768L29764S11O0.box = b := Option.some.inj (sourceP768L29764S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0203.rowP768L29764S11O0 p w inside
  · subst k
    have same : P768L29764S12O0.box = b := Option.some.inj (sourceP768L29764S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0203.rowP768L29764S12O0 p w inside
  · subst k
    have same : P768L29767S6O0.box = b := Option.some.inj (sourceP768L29767S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0203.rowP768L29767S6O0 p w inside
  · subst k
    have same : P768L29767S11O0.box = b := Option.some.inj (sourceP768L29767S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0203.rowP768L29767S11O0 p w inside
  · subst k
    have same : P768L29767S15O0.box = b := Option.some.inj (sourceP768L29767S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0203.rowP768L29767S15O0 p w inside
  · subst k
    have same : P768L29768S12O0.box = b := Option.some.inj (sourceP768L29768S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0203.rowP768L29768S12O0 p w inside
  · subst k
    have same : P768L29771S1O0.box = b := Option.some.inj (sourceP768L29771S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0203.rowP768L29771S1O0 p w inside
  · subst k
    have same : P768L29771S10O0.box = b := Option.some.inj (sourceP768L29771S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0203.rowP768L29771S10O0 p w inside
  · subst k
    have same : P768L29771S12O0.box = b := Option.some.inj (sourceP768L29771S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0203.rowP768L29771S12O0 p w inside
  · subst k
    have same : P768L29771S13O0.box = b := Option.some.inj (sourceP768L29771S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0203.rowP768L29771S13O0 p w inside
  · subst k
    have same : P768L29771S17O0.box = b := Option.some.inj (sourceP768L29771S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0203.rowP768L29771S17O0 p w inside
  · subst k
    have same : P768L29771S18O0.box = b := Option.some.inj (sourceP768L29771S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0203.rowP768L29771S18O0 p w inside
  · subst k
    have same : P768L29776S1O0.box = b := Option.some.inj (sourceP768L29776S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0203.rowP768L29776S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0203
