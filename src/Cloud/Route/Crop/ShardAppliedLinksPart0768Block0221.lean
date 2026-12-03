import Cloud.Route.Crop.AppliedLinksPart0768Block0221
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0221
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,30261,5,0),P768L30261S5O0.box),((768,30267,0,0),P768L30267S0O0.box),((768,30274,1,0),P768L30274S1O0.box),((768,30276,0,0),P768L30276S0O0.box),((768,30276,1,0),P768L30276S1O0.box),((768,30280,2,0),P768L30280S2O0.box),((768,30291,5,0),P768L30291S5O0.box),((768,30299,5,0),P768L30299S5O0.box),((768,30299,6,0),P768L30299S6O0.box),((768,30299,13,0),P768L30299S13O0.box),((768,30299,15,0),P768L30299S15O0.box),((768,30300,7,0),P768L30300S7O0.box),((768,30300,8,0),P768L30300S8O0.box),((768,30301,18,0),P768L30301S18O0.box),((768,30302,5,0),P768L30302S5O0.box),((768,30302,7,0),P768L30302S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L30261S5O0 : source (768,30261,5,0) = some P768L30261S5O0.box := by decide +kernel
theorem sourceP768L30267S0O0 : source (768,30267,0,0) = some P768L30267S0O0.box := by decide +kernel
theorem sourceP768L30274S1O0 : source (768,30274,1,0) = some P768L30274S1O0.box := by decide +kernel
theorem sourceP768L30276S0O0 : source (768,30276,0,0) = some P768L30276S0O0.box := by decide +kernel
theorem sourceP768L30276S1O0 : source (768,30276,1,0) = some P768L30276S1O0.box := by decide +kernel
theorem sourceP768L30280S2O0 : source (768,30280,2,0) = some P768L30280S2O0.box := by decide +kernel
theorem sourceP768L30291S5O0 : source (768,30291,5,0) = some P768L30291S5O0.box := by decide +kernel
theorem sourceP768L30299S5O0 : source (768,30299,5,0) = some P768L30299S5O0.box := by decide +kernel
theorem sourceP768L30299S6O0 : source (768,30299,6,0) = some P768L30299S6O0.box := by decide +kernel
theorem sourceP768L30299S13O0 : source (768,30299,13,0) = some P768L30299S13O0.box := by decide +kernel
theorem sourceP768L30299S15O0 : source (768,30299,15,0) = some P768L30299S15O0.box := by decide +kernel
theorem sourceP768L30300S7O0 : source (768,30300,7,0) = some P768L30300S7O0.box := by decide +kernel
theorem sourceP768L30300S8O0 : source (768,30300,8,0) = some P768L30300S8O0.box := by decide +kernel
theorem sourceP768L30301S18O0 : source (768,30301,18,0) = some P768L30301S18O0.box := by decide +kernel
theorem sourceP768L30302S5O0 : source (768,30302,5,0) = some P768L30302S5O0.box := by decide +kernel
theorem sourceP768L30302S7O0 : source (768,30302,7,0) = some P768L30302S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,30261,5,0) ∨ k = (768,30267,0,0) ∨ k = (768,30274,1,0) ∨ k = (768,30276,0,0) ∨ k = (768,30276,1,0) ∨ k = (768,30280,2,0) ∨ k = (768,30291,5,0) ∨ k = (768,30299,5,0) ∨ k = (768,30299,6,0) ∨ k = (768,30299,13,0) ∨ k = (768,30299,15,0) ∨ k = (768,30300,7,0) ∨ k = (768,30300,8,0) ∨ k = (768,30301,18,0) ∨ k = (768,30302,5,0) ∨ k = (768,30302,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L30261S5O0.box = b := Option.some.inj (sourceP768L30261S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0221.rowP768L30261S5O0 p w inside
  · subst k
    have same : P768L30267S0O0.box = b := Option.some.inj (sourceP768L30267S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0221.rowP768L30267S0O0 p w inside
  · subst k
    have same : P768L30274S1O0.box = b := Option.some.inj (sourceP768L30274S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0221.rowP768L30274S1O0 p w inside
  · subst k
    have same : P768L30276S0O0.box = b := Option.some.inj (sourceP768L30276S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0221.rowP768L30276S0O0 p w inside
  · subst k
    have same : P768L30276S1O0.box = b := Option.some.inj (sourceP768L30276S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0221.rowP768L30276S1O0 p w inside
  · subst k
    have same : P768L30280S2O0.box = b := Option.some.inj (sourceP768L30280S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0221.rowP768L30280S2O0 p w inside
  · subst k
    have same : P768L30291S5O0.box = b := Option.some.inj (sourceP768L30291S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0221.rowP768L30291S5O0 p w inside
  · subst k
    have same : P768L30299S5O0.box = b := Option.some.inj (sourceP768L30299S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0221.rowP768L30299S5O0 p w inside
  · subst k
    have same : P768L30299S6O0.box = b := Option.some.inj (sourceP768L30299S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0221.rowP768L30299S6O0 p w inside
  · subst k
    have same : P768L30299S13O0.box = b := Option.some.inj (sourceP768L30299S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0221.rowP768L30299S13O0 p w inside
  · subst k
    have same : P768L30299S15O0.box = b := Option.some.inj (sourceP768L30299S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0221.rowP768L30299S15O0 p w inside
  · subst k
    have same : P768L30300S7O0.box = b := Option.some.inj (sourceP768L30300S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0221.rowP768L30300S7O0 p w inside
  · subst k
    have same : P768L30300S8O0.box = b := Option.some.inj (sourceP768L30300S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0221.rowP768L30300S8O0 p w inside
  · subst k
    have same : P768L30301S18O0.box = b := Option.some.inj (sourceP768L30301S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0221.rowP768L30301S18O0 p w inside
  · subst k
    have same : P768L30302S5O0.box = b := Option.some.inj (sourceP768L30302S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0221.rowP768L30302S5O0 p w inside
  · subst k
    have same : P768L30302S7O0.box = b := Option.some.inj (sourceP768L30302S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0221.rowP768L30302S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0221
