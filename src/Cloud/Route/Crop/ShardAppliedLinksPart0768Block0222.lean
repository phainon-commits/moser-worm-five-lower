import Cloud.Route.Crop.AppliedLinksPart0768Block0222
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0222
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,30309,1,0),P768L30309S1O0.box),((768,30309,2,0),P768L30309S2O0.box),((768,30315,19,0),P768L30315S19O0.box),((768,30316,16,0),P768L30316S16O0.box),((768,30318,6,0),P768L30318S6O0.box),((768,30320,0,0),P768L30320S0O0.box),((768,30320,1,0),P768L30320S1O0.box),((768,30320,2,0),P768L30320S2O0.box),((768,30320,5,0),P768L30320S5O0.box),((768,30320,7,0),P768L30320S7O0.box),((768,30320,8,0),P768L30320S8O0.box),((768,30325,0,0),P768L30325S0O0.box),((768,30326,2,0),P768L30326S2O0.box),((768,30332,4,0),P768L30332S4O0.box),((768,30332,7,0),P768L30332S7O0.box),((768,30332,8,0),P768L30332S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L30309S1O0 : source (768,30309,1,0) = some P768L30309S1O0.box := by decide +kernel
theorem sourceP768L30309S2O0 : source (768,30309,2,0) = some P768L30309S2O0.box := by decide +kernel
theorem sourceP768L30315S19O0 : source (768,30315,19,0) = some P768L30315S19O0.box := by decide +kernel
theorem sourceP768L30316S16O0 : source (768,30316,16,0) = some P768L30316S16O0.box := by decide +kernel
theorem sourceP768L30318S6O0 : source (768,30318,6,0) = some P768L30318S6O0.box := by decide +kernel
theorem sourceP768L30320S0O0 : source (768,30320,0,0) = some P768L30320S0O0.box := by decide +kernel
theorem sourceP768L30320S1O0 : source (768,30320,1,0) = some P768L30320S1O0.box := by decide +kernel
theorem sourceP768L30320S2O0 : source (768,30320,2,0) = some P768L30320S2O0.box := by decide +kernel
theorem sourceP768L30320S5O0 : source (768,30320,5,0) = some P768L30320S5O0.box := by decide +kernel
theorem sourceP768L30320S7O0 : source (768,30320,7,0) = some P768L30320S7O0.box := by decide +kernel
theorem sourceP768L30320S8O0 : source (768,30320,8,0) = some P768L30320S8O0.box := by decide +kernel
theorem sourceP768L30325S0O0 : source (768,30325,0,0) = some P768L30325S0O0.box := by decide +kernel
theorem sourceP768L30326S2O0 : source (768,30326,2,0) = some P768L30326S2O0.box := by decide +kernel
theorem sourceP768L30332S4O0 : source (768,30332,4,0) = some P768L30332S4O0.box := by decide +kernel
theorem sourceP768L30332S7O0 : source (768,30332,7,0) = some P768L30332S7O0.box := by decide +kernel
theorem sourceP768L30332S8O0 : source (768,30332,8,0) = some P768L30332S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,30309,1,0) ∨ k = (768,30309,2,0) ∨ k = (768,30315,19,0) ∨ k = (768,30316,16,0) ∨ k = (768,30318,6,0) ∨ k = (768,30320,0,0) ∨ k = (768,30320,1,0) ∨ k = (768,30320,2,0) ∨ k = (768,30320,5,0) ∨ k = (768,30320,7,0) ∨ k = (768,30320,8,0) ∨ k = (768,30325,0,0) ∨ k = (768,30326,2,0) ∨ k = (768,30332,4,0) ∨ k = (768,30332,7,0) ∨ k = (768,30332,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L30309S1O0.box = b := Option.some.inj (sourceP768L30309S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0222.rowP768L30309S1O0 p w inside
  · subst k
    have same : P768L30309S2O0.box = b := Option.some.inj (sourceP768L30309S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0222.rowP768L30309S2O0 p w inside
  · subst k
    have same : P768L30315S19O0.box = b := Option.some.inj (sourceP768L30315S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0222.rowP768L30315S19O0 p w inside
  · subst k
    have same : P768L30316S16O0.box = b := Option.some.inj (sourceP768L30316S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0222.rowP768L30316S16O0 p w inside
  · subst k
    have same : P768L30318S6O0.box = b := Option.some.inj (sourceP768L30318S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0222.rowP768L30318S6O0 p w inside
  · subst k
    have same : P768L30320S0O0.box = b := Option.some.inj (sourceP768L30320S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0222.rowP768L30320S0O0 p w inside
  · subst k
    have same : P768L30320S1O0.box = b := Option.some.inj (sourceP768L30320S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0222.rowP768L30320S1O0 p w inside
  · subst k
    have same : P768L30320S2O0.box = b := Option.some.inj (sourceP768L30320S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0222.rowP768L30320S2O0 p w inside
  · subst k
    have same : P768L30320S5O0.box = b := Option.some.inj (sourceP768L30320S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0222.rowP768L30320S5O0 p w inside
  · subst k
    have same : P768L30320S7O0.box = b := Option.some.inj (sourceP768L30320S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0222.rowP768L30320S7O0 p w inside
  · subst k
    have same : P768L30320S8O0.box = b := Option.some.inj (sourceP768L30320S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0222.rowP768L30320S8O0 p w inside
  · subst k
    have same : P768L30325S0O0.box = b := Option.some.inj (sourceP768L30325S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0222.rowP768L30325S0O0 p w inside
  · subst k
    have same : P768L30326S2O0.box = b := Option.some.inj (sourceP768L30326S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0222.rowP768L30326S2O0 p w inside
  · subst k
    have same : P768L30332S4O0.box = b := Option.some.inj (sourceP768L30332S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0222.rowP768L30332S4O0 p w inside
  · subst k
    have same : P768L30332S7O0.box = b := Option.some.inj (sourceP768L30332S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0222.rowP768L30332S7O0 p w inside
  · subst k
    have same : P768L30332S8O0.box = b := Option.some.inj (sourceP768L30332S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0222.rowP768L30332S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0222
