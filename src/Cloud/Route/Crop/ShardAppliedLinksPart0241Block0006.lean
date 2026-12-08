import Cloud.Route.Crop.AppliedLinksPart0241Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0241Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((241,359,0,0),P241L359S0O0.box),((241,359,1,0),P241L359S1O0.box),((241,359,2,0),P241L359S2O0.box),((241,359,5,0),P241L359S5O0.box),((241,1176,0,0),P241L1176S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP241L359S0O0 : source (241,359,0,0) = some P241L359S0O0.box := by decide +kernel
theorem sourceP241L359S1O0 : source (241,359,1,0) = some P241L359S1O0.box := by decide +kernel
theorem sourceP241L359S2O0 : source (241,359,2,0) = some P241L359S2O0.box := by decide +kernel
theorem sourceP241L359S5O0 : source (241,359,5,0) = some P241L359S5O0.box := by decide +kernel
theorem sourceP241L1176S0O0 : source (241,1176,0,0) = some P241L1176S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (241,359,0,0) ∨ k = (241,359,1,0) ∨ k = (241,359,2,0) ∨ k = (241,359,5,0) ∨ k = (241,1176,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0241.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4
  · subst k
    have same : P241L359S0O0.box = b := Option.some.inj (sourceP241L359S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0006.rowP241L359S0O0 p w inside
  · subst k
    have same : P241L359S1O0.box = b := Option.some.inj (sourceP241L359S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0006.rowP241L359S1O0 p w inside
  · subst k
    have same : P241L359S2O0.box = b := Option.some.inj (sourceP241L359S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0006.rowP241L359S2O0 p w inside
  · subst k
    have same : P241L359S5O0.box = b := Option.some.inj (sourceP241L359S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0006.rowP241L359S5O0 p w inside
  · subst k
    have same : P241L1176S0O0.box = b := Option.some.inj (sourceP241L1176S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0006.rowP241L1176S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0241Block0006
