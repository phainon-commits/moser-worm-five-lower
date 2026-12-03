import Cloud.Route.Crop.AppliedLinksPart0768Block0239
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0239
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,30943,6,0),P768L30943S6O0.box),((768,30943,7,0),P768L30943S7O0.box),((768,30943,8,0),P768L30943S8O0.box),((768,30943,9,0),P768L30943S9O0.box),((768,30943,10,0),P768L30943S10O0.box),((768,30943,11,0),P768L30943S11O0.box),((768,30943,12,0),P768L30943S12O0.box),((768,30943,13,0),P768L30943S13O0.box),((768,31000,2,0),P768L31000S2O0.box),((768,31001,21,0),P768L31001S21O0.box),((768,31001,22,0),P768L31001S22O0.box),((768,31001,28,0),P768L31001S28O0.box),((768,31034,0,0),P768L31034S0O0.box),((768,31035,0,0),P768L31035S0O0.box),((768,31035,4,0),P768L31035S4O0.box),((768,31036,4,0),P768L31036S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L30943S6O0 : source (768,30943,6,0) = some P768L30943S6O0.box := by decide +kernel
theorem sourceP768L30943S7O0 : source (768,30943,7,0) = some P768L30943S7O0.box := by decide +kernel
theorem sourceP768L30943S8O0 : source (768,30943,8,0) = some P768L30943S8O0.box := by decide +kernel
theorem sourceP768L30943S9O0 : source (768,30943,9,0) = some P768L30943S9O0.box := by decide +kernel
theorem sourceP768L30943S10O0 : source (768,30943,10,0) = some P768L30943S10O0.box := by decide +kernel
theorem sourceP768L30943S11O0 : source (768,30943,11,0) = some P768L30943S11O0.box := by decide +kernel
theorem sourceP768L30943S12O0 : source (768,30943,12,0) = some P768L30943S12O0.box := by decide +kernel
theorem sourceP768L30943S13O0 : source (768,30943,13,0) = some P768L30943S13O0.box := by decide +kernel
theorem sourceP768L31000S2O0 : source (768,31000,2,0) = some P768L31000S2O0.box := by decide +kernel
theorem sourceP768L31001S21O0 : source (768,31001,21,0) = some P768L31001S21O0.box := by decide +kernel
theorem sourceP768L31001S22O0 : source (768,31001,22,0) = some P768L31001S22O0.box := by decide +kernel
theorem sourceP768L31001S28O0 : source (768,31001,28,0) = some P768L31001S28O0.box := by decide +kernel
theorem sourceP768L31034S0O0 : source (768,31034,0,0) = some P768L31034S0O0.box := by decide +kernel
theorem sourceP768L31035S0O0 : source (768,31035,0,0) = some P768L31035S0O0.box := by decide +kernel
theorem sourceP768L31035S4O0 : source (768,31035,4,0) = some P768L31035S4O0.box := by decide +kernel
theorem sourceP768L31036S4O0 : source (768,31036,4,0) = some P768L31036S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,30943,6,0) ∨ k = (768,30943,7,0) ∨ k = (768,30943,8,0) ∨ k = (768,30943,9,0) ∨ k = (768,30943,10,0) ∨ k = (768,30943,11,0) ∨ k = (768,30943,12,0) ∨ k = (768,30943,13,0) ∨ k = (768,31000,2,0) ∨ k = (768,31001,21,0) ∨ k = (768,31001,22,0) ∨ k = (768,31001,28,0) ∨ k = (768,31034,0,0) ∨ k = (768,31035,0,0) ∨ k = (768,31035,4,0) ∨ k = (768,31036,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L30943S6O0.box = b := Option.some.inj (sourceP768L30943S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0239.rowP768L30943S6O0 p w inside
  · subst k
    have same : P768L30943S7O0.box = b := Option.some.inj (sourceP768L30943S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0239.rowP768L30943S7O0 p w inside
  · subst k
    have same : P768L30943S8O0.box = b := Option.some.inj (sourceP768L30943S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0239.rowP768L30943S8O0 p w inside
  · subst k
    have same : P768L30943S9O0.box = b := Option.some.inj (sourceP768L30943S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0239.rowP768L30943S9O0 p w inside
  · subst k
    have same : P768L30943S10O0.box = b := Option.some.inj (sourceP768L30943S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0239.rowP768L30943S10O0 p w inside
  · subst k
    have same : P768L30943S11O0.box = b := Option.some.inj (sourceP768L30943S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0239.rowP768L30943S11O0 p w inside
  · subst k
    have same : P768L30943S12O0.box = b := Option.some.inj (sourceP768L30943S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0239.rowP768L30943S12O0 p w inside
  · subst k
    have same : P768L30943S13O0.box = b := Option.some.inj (sourceP768L30943S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0239.rowP768L30943S13O0 p w inside
  · subst k
    have same : P768L31000S2O0.box = b := Option.some.inj (sourceP768L31000S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0239.rowP768L31000S2O0 p w inside
  · subst k
    have same : P768L31001S21O0.box = b := Option.some.inj (sourceP768L31001S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0239.rowP768L31001S21O0 p w inside
  · subst k
    have same : P768L31001S22O0.box = b := Option.some.inj (sourceP768L31001S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0239.rowP768L31001S22O0 p w inside
  · subst k
    have same : P768L31001S28O0.box = b := Option.some.inj (sourceP768L31001S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0239.rowP768L31001S28O0 p w inside
  · subst k
    have same : P768L31034S0O0.box = b := Option.some.inj (sourceP768L31034S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0239.rowP768L31034S0O0 p w inside
  · subst k
    have same : P768L31035S0O0.box = b := Option.some.inj (sourceP768L31035S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0239.rowP768L31035S0O0 p w inside
  · subst k
    have same : P768L31035S4O0.box = b := Option.some.inj (sourceP768L31035S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0239.rowP768L31035S4O0 p w inside
  · subst k
    have same : P768L31036S4O0.box = b := Option.some.inj (sourceP768L31036S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0239.rowP768L31036S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0239
