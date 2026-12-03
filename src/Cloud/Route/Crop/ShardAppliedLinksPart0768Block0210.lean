import Cloud.Route.Crop.AppliedLinksPart0768Block0210
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0210
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,29994,0,0),P768L29994S0O0.box),((768,30023,1,0),P768L30023S1O0.box),((768,30023,6,0),P768L30023S6O0.box),((768,30023,7,0),P768L30023S7O0.box),((768,30023,10,0),P768L30023S10O0.box),((768,30036,8,0),P768L30036S8O0.box),((768,30036,26,0),P768L30036S26O0.box),((768,30036,27,0),P768L30036S27O0.box),((768,30038,1,0),P768L30038S1O0.box),((768,30038,10,0),P768L30038S10O0.box),((768,30038,11,0),P768L30038S11O0.box),((768,30038,12,0),P768L30038S12O0.box),((768,30038,13,0),P768L30038S13O0.box),((768,30038,18,0),P768L30038S18O0.box),((768,30038,19,0),P768L30038S19O0.box),((768,30039,6,0),P768L30039S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L29994S0O0 : source (768,29994,0,0) = some P768L29994S0O0.box := by decide +kernel
theorem sourceP768L30023S1O0 : source (768,30023,1,0) = some P768L30023S1O0.box := by decide +kernel
theorem sourceP768L30023S6O0 : source (768,30023,6,0) = some P768L30023S6O0.box := by decide +kernel
theorem sourceP768L30023S7O0 : source (768,30023,7,0) = some P768L30023S7O0.box := by decide +kernel
theorem sourceP768L30023S10O0 : source (768,30023,10,0) = some P768L30023S10O0.box := by decide +kernel
theorem sourceP768L30036S8O0 : source (768,30036,8,0) = some P768L30036S8O0.box := by decide +kernel
theorem sourceP768L30036S26O0 : source (768,30036,26,0) = some P768L30036S26O0.box := by decide +kernel
theorem sourceP768L30036S27O0 : source (768,30036,27,0) = some P768L30036S27O0.box := by decide +kernel
theorem sourceP768L30038S1O0 : source (768,30038,1,0) = some P768L30038S1O0.box := by decide +kernel
theorem sourceP768L30038S10O0 : source (768,30038,10,0) = some P768L30038S10O0.box := by decide +kernel
theorem sourceP768L30038S11O0 : source (768,30038,11,0) = some P768L30038S11O0.box := by decide +kernel
theorem sourceP768L30038S12O0 : source (768,30038,12,0) = some P768L30038S12O0.box := by decide +kernel
theorem sourceP768L30038S13O0 : source (768,30038,13,0) = some P768L30038S13O0.box := by decide +kernel
theorem sourceP768L30038S18O0 : source (768,30038,18,0) = some P768L30038S18O0.box := by decide +kernel
theorem sourceP768L30038S19O0 : source (768,30038,19,0) = some P768L30038S19O0.box := by decide +kernel
theorem sourceP768L30039S6O0 : source (768,30039,6,0) = some P768L30039S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,29994,0,0) ∨ k = (768,30023,1,0) ∨ k = (768,30023,6,0) ∨ k = (768,30023,7,0) ∨ k = (768,30023,10,0) ∨ k = (768,30036,8,0) ∨ k = (768,30036,26,0) ∨ k = (768,30036,27,0) ∨ k = (768,30038,1,0) ∨ k = (768,30038,10,0) ∨ k = (768,30038,11,0) ∨ k = (768,30038,12,0) ∨ k = (768,30038,13,0) ∨ k = (768,30038,18,0) ∨ k = (768,30038,19,0) ∨ k = (768,30039,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L29994S0O0.box = b := Option.some.inj (sourceP768L29994S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0210.rowP768L29994S0O0 p w inside
  · subst k
    have same : P768L30023S1O0.box = b := Option.some.inj (sourceP768L30023S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0210.rowP768L30023S1O0 p w inside
  · subst k
    have same : P768L30023S6O0.box = b := Option.some.inj (sourceP768L30023S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0210.rowP768L30023S6O0 p w inside
  · subst k
    have same : P768L30023S7O0.box = b := Option.some.inj (sourceP768L30023S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0210.rowP768L30023S7O0 p w inside
  · subst k
    have same : P768L30023S10O0.box = b := Option.some.inj (sourceP768L30023S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0210.rowP768L30023S10O0 p w inside
  · subst k
    have same : P768L30036S8O0.box = b := Option.some.inj (sourceP768L30036S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0210.rowP768L30036S8O0 p w inside
  · subst k
    have same : P768L30036S26O0.box = b := Option.some.inj (sourceP768L30036S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0210.rowP768L30036S26O0 p w inside
  · subst k
    have same : P768L30036S27O0.box = b := Option.some.inj (sourceP768L30036S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0210.rowP768L30036S27O0 p w inside
  · subst k
    have same : P768L30038S1O0.box = b := Option.some.inj (sourceP768L30038S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0210.rowP768L30038S1O0 p w inside
  · subst k
    have same : P768L30038S10O0.box = b := Option.some.inj (sourceP768L30038S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0210.rowP768L30038S10O0 p w inside
  · subst k
    have same : P768L30038S11O0.box = b := Option.some.inj (sourceP768L30038S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0210.rowP768L30038S11O0 p w inside
  · subst k
    have same : P768L30038S12O0.box = b := Option.some.inj (sourceP768L30038S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0210.rowP768L30038S12O0 p w inside
  · subst k
    have same : P768L30038S13O0.box = b := Option.some.inj (sourceP768L30038S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0210.rowP768L30038S13O0 p w inside
  · subst k
    have same : P768L30038S18O0.box = b := Option.some.inj (sourceP768L30038S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0210.rowP768L30038S18O0 p w inside
  · subst k
    have same : P768L30038S19O0.box = b := Option.some.inj (sourceP768L30038S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0210.rowP768L30038S19O0 p w inside
  · subst k
    have same : P768L30039S6O0.box = b := Option.some.inj (sourceP768L30039S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0210.rowP768L30039S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0210
