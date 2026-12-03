import Cloud.Route.Crop.AppliedLinksPart0334Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0334Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((334,193,0,0),P334L193S0O0.box),((334,193,1,0),P334L193S1O0.box),((334,250,4,0),P334L250S4O0.box),((334,251,1,0),P334L251S1O0.box),((334,303,1,0),P334L303S1O0.box),((334,303,2,0),P334L303S2O0.box),((334,313,1,0),P334L313S1O0.box),((334,328,2,0),P334L328S2O0.box),((334,328,4,0),P334L328S4O0.box),((334,352,0,0),P334L352S0O0.box),((334,377,0,0),P334L377S0O0.box),((334,449,7,0),P334L449S7O0.box),((334,449,11,0),P334L449S11O0.box),((334,452,1,0),P334L452S1O0.box),((334,465,0,0),P334L465S0O0.box),((334,523,0,0),P334L523S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP334L193S0O0 : source (334,193,0,0) = some P334L193S0O0.box := by decide +kernel
theorem sourceP334L193S1O0 : source (334,193,1,0) = some P334L193S1O0.box := by decide +kernel
theorem sourceP334L250S4O0 : source (334,250,4,0) = some P334L250S4O0.box := by decide +kernel
theorem sourceP334L251S1O0 : source (334,251,1,0) = some P334L251S1O0.box := by decide +kernel
theorem sourceP334L303S1O0 : source (334,303,1,0) = some P334L303S1O0.box := by decide +kernel
theorem sourceP334L303S2O0 : source (334,303,2,0) = some P334L303S2O0.box := by decide +kernel
theorem sourceP334L313S1O0 : source (334,313,1,0) = some P334L313S1O0.box := by decide +kernel
theorem sourceP334L328S2O0 : source (334,328,2,0) = some P334L328S2O0.box := by decide +kernel
theorem sourceP334L328S4O0 : source (334,328,4,0) = some P334L328S4O0.box := by decide +kernel
theorem sourceP334L352S0O0 : source (334,352,0,0) = some P334L352S0O0.box := by decide +kernel
theorem sourceP334L377S0O0 : source (334,377,0,0) = some P334L377S0O0.box := by decide +kernel
theorem sourceP334L449S7O0 : source (334,449,7,0) = some P334L449S7O0.box := by decide +kernel
theorem sourceP334L449S11O0 : source (334,449,11,0) = some P334L449S11O0.box := by decide +kernel
theorem sourceP334L452S1O0 : source (334,452,1,0) = some P334L452S1O0.box := by decide +kernel
theorem sourceP334L465S0O0 : source (334,465,0,0) = some P334L465S0O0.box := by decide +kernel
theorem sourceP334L523S0O0 : source (334,523,0,0) = some P334L523S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (334,193,0,0) ∨ k = (334,193,1,0) ∨ k = (334,250,4,0) ∨ k = (334,251,1,0) ∨ k = (334,303,1,0) ∨ k = (334,303,2,0) ∨ k = (334,313,1,0) ∨ k = (334,328,2,0) ∨ k = (334,328,4,0) ∨ k = (334,352,0,0) ∨ k = (334,377,0,0) ∨ k = (334,449,7,0) ∨ k = (334,449,11,0) ∨ k = (334,452,1,0) ∨ k = (334,465,0,0) ∨ k = (334,523,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0334.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P334L193S0O0.box = b := Option.some.inj (sourceP334L193S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0000.rowP334L193S0O0 p w inside
  · subst k
    have same : P334L193S1O0.box = b := Option.some.inj (sourceP334L193S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0000.rowP334L193S1O0 p w inside
  · subst k
    have same : P334L250S4O0.box = b := Option.some.inj (sourceP334L250S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0000.rowP334L250S4O0 p w inside
  · subst k
    have same : P334L251S1O0.box = b := Option.some.inj (sourceP334L251S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0000.rowP334L251S1O0 p w inside
  · subst k
    have same : P334L303S1O0.box = b := Option.some.inj (sourceP334L303S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0000.rowP334L303S1O0 p w inside
  · subst k
    have same : P334L303S2O0.box = b := Option.some.inj (sourceP334L303S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0000.rowP334L303S2O0 p w inside
  · subst k
    have same : P334L313S1O0.box = b := Option.some.inj (sourceP334L313S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0000.rowP334L313S1O0 p w inside
  · subst k
    have same : P334L328S2O0.box = b := Option.some.inj (sourceP334L328S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0000.rowP334L328S2O0 p w inside
  · subst k
    have same : P334L328S4O0.box = b := Option.some.inj (sourceP334L328S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0000.rowP334L328S4O0 p w inside
  · subst k
    have same : P334L352S0O0.box = b := Option.some.inj (sourceP334L352S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0000.rowP334L352S0O0 p w inside
  · subst k
    have same : P334L377S0O0.box = b := Option.some.inj (sourceP334L377S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0000.rowP334L377S0O0 p w inside
  · subst k
    have same : P334L449S7O0.box = b := Option.some.inj (sourceP334L449S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0000.rowP334L449S7O0 p w inside
  · subst k
    have same : P334L449S11O0.box = b := Option.some.inj (sourceP334L449S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0000.rowP334L449S11O0 p w inside
  · subst k
    have same : P334L452S1O0.box = b := Option.some.inj (sourceP334L452S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0000.rowP334L452S1O0 p w inside
  · subst k
    have same : P334L465S0O0.box = b := Option.some.inj (sourceP334L465S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0000.rowP334L465S0O0 p w inside
  · subst k
    have same : P334L523S0O0.box = b := Option.some.inj (sourceP334L523S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0000.rowP334L523S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0334Block0000
