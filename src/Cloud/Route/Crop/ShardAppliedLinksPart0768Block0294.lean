import Cloud.Route.Crop.AppliedLinksPart0768Block0294
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0294
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,36285,17,0),P768L36285S17O0.box),((768,36285,21,0),P768L36285S21O0.box),((768,36345,6,0),P768L36345S6O0.box),((768,36345,7,0),P768L36345S7O0.box),((768,36356,12,0),P768L36356S12O0.box),((768,36356,13,0),P768L36356S13O0.box),((768,36438,4,0),P768L36438S4O0.box),((768,36438,6,0),P768L36438S6O0.box),((768,36467,0,0),P768L36467S0O0.box),((768,36467,10,0),P768L36467S10O0.box),((768,36467,11,0),P768L36467S11O0.box),((768,36486,0,0),P768L36486S0O0.box),((768,36486,1,0),P768L36486S1O0.box),((768,36486,18,0),P768L36486S18O0.box),((768,36486,21,0),P768L36486S21O0.box),((768,36486,24,0),P768L36486S24O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L36285S17O0 : source (768,36285,17,0) = some P768L36285S17O0.box := by decide +kernel
theorem sourceP768L36285S21O0 : source (768,36285,21,0) = some P768L36285S21O0.box := by decide +kernel
theorem sourceP768L36345S6O0 : source (768,36345,6,0) = some P768L36345S6O0.box := by decide +kernel
theorem sourceP768L36345S7O0 : source (768,36345,7,0) = some P768L36345S7O0.box := by decide +kernel
theorem sourceP768L36356S12O0 : source (768,36356,12,0) = some P768L36356S12O0.box := by decide +kernel
theorem sourceP768L36356S13O0 : source (768,36356,13,0) = some P768L36356S13O0.box := by decide +kernel
theorem sourceP768L36438S4O0 : source (768,36438,4,0) = some P768L36438S4O0.box := by decide +kernel
theorem sourceP768L36438S6O0 : source (768,36438,6,0) = some P768L36438S6O0.box := by decide +kernel
theorem sourceP768L36467S0O0 : source (768,36467,0,0) = some P768L36467S0O0.box := by decide +kernel
theorem sourceP768L36467S10O0 : source (768,36467,10,0) = some P768L36467S10O0.box := by decide +kernel
theorem sourceP768L36467S11O0 : source (768,36467,11,0) = some P768L36467S11O0.box := by decide +kernel
theorem sourceP768L36486S0O0 : source (768,36486,0,0) = some P768L36486S0O0.box := by decide +kernel
theorem sourceP768L36486S1O0 : source (768,36486,1,0) = some P768L36486S1O0.box := by decide +kernel
theorem sourceP768L36486S18O0 : source (768,36486,18,0) = some P768L36486S18O0.box := by decide +kernel
theorem sourceP768L36486S21O0 : source (768,36486,21,0) = some P768L36486S21O0.box := by decide +kernel
theorem sourceP768L36486S24O0 : source (768,36486,24,0) = some P768L36486S24O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,36285,17,0) ∨ k = (768,36285,21,0) ∨ k = (768,36345,6,0) ∨ k = (768,36345,7,0) ∨ k = (768,36356,12,0) ∨ k = (768,36356,13,0) ∨ k = (768,36438,4,0) ∨ k = (768,36438,6,0) ∨ k = (768,36467,0,0) ∨ k = (768,36467,10,0) ∨ k = (768,36467,11,0) ∨ k = (768,36486,0,0) ∨ k = (768,36486,1,0) ∨ k = (768,36486,18,0) ∨ k = (768,36486,21,0) ∨ k = (768,36486,24,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L36285S17O0.box = b := Option.some.inj (sourceP768L36285S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0294.rowP768L36285S17O0 p w inside
  · subst k
    have same : P768L36285S21O0.box = b := Option.some.inj (sourceP768L36285S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0294.rowP768L36285S21O0 p w inside
  · subst k
    have same : P768L36345S6O0.box = b := Option.some.inj (sourceP768L36345S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0294.rowP768L36345S6O0 p w inside
  · subst k
    have same : P768L36345S7O0.box = b := Option.some.inj (sourceP768L36345S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0294.rowP768L36345S7O0 p w inside
  · subst k
    have same : P768L36356S12O0.box = b := Option.some.inj (sourceP768L36356S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0294.rowP768L36356S12O0 p w inside
  · subst k
    have same : P768L36356S13O0.box = b := Option.some.inj (sourceP768L36356S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0294.rowP768L36356S13O0 p w inside
  · subst k
    have same : P768L36438S4O0.box = b := Option.some.inj (sourceP768L36438S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0294.rowP768L36438S4O0 p w inside
  · subst k
    have same : P768L36438S6O0.box = b := Option.some.inj (sourceP768L36438S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0294.rowP768L36438S6O0 p w inside
  · subst k
    have same : P768L36467S0O0.box = b := Option.some.inj (sourceP768L36467S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0294.rowP768L36467S0O0 p w inside
  · subst k
    have same : P768L36467S10O0.box = b := Option.some.inj (sourceP768L36467S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0294.rowP768L36467S10O0 p w inside
  · subst k
    have same : P768L36467S11O0.box = b := Option.some.inj (sourceP768L36467S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0294.rowP768L36467S11O0 p w inside
  · subst k
    have same : P768L36486S0O0.box = b := Option.some.inj (sourceP768L36486S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0294.rowP768L36486S0O0 p w inside
  · subst k
    have same : P768L36486S1O0.box = b := Option.some.inj (sourceP768L36486S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0294.rowP768L36486S1O0 p w inside
  · subst k
    have same : P768L36486S18O0.box = b := Option.some.inj (sourceP768L36486S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0294.rowP768L36486S18O0 p w inside
  · subst k
    have same : P768L36486S21O0.box = b := Option.some.inj (sourceP768L36486S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0294.rowP768L36486S21O0 p w inside
  · subst k
    have same : P768L36486S24O0.box = b := Option.some.inj (sourceP768L36486S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0294.rowP768L36486S24O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0294
