import Cloud.Route.Crop.AppliedLinksPart0765Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0765Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((765,51,2,0),P765L51S2O0.box),((765,51,4,0),P765L51S4O0.box),((765,51,5,0),P765L51S5O0.box),((765,51,7,0),P765L51S7O0.box),((765,51,8,0),P765L51S8O0.box),((765,51,10,0),P765L51S10O0.box),((765,51,14,0),P765L51S14O0.box),((765,51,16,0),P765L51S16O0.box),((765,65,4,0),P765L65S4O0.box),((765,215,0,0),P765L215S0O0.box),((765,215,1,0),P765L215S1O0.box),((765,225,0,0),P765L225S0O0.box),((765,225,2,0),P765L225S2O0.box),((765,225,4,0),P765L225S4O0.box),((765,225,5,0),P765L225S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP765L51S2O0 : source (765,51,2,0) = some P765L51S2O0.box := by decide +kernel
theorem sourceP765L51S4O0 : source (765,51,4,0) = some P765L51S4O0.box := by decide +kernel
theorem sourceP765L51S5O0 : source (765,51,5,0) = some P765L51S5O0.box := by decide +kernel
theorem sourceP765L51S7O0 : source (765,51,7,0) = some P765L51S7O0.box := by decide +kernel
theorem sourceP765L51S8O0 : source (765,51,8,0) = some P765L51S8O0.box := by decide +kernel
theorem sourceP765L51S10O0 : source (765,51,10,0) = some P765L51S10O0.box := by decide +kernel
theorem sourceP765L51S14O0 : source (765,51,14,0) = some P765L51S14O0.box := by decide +kernel
theorem sourceP765L51S16O0 : source (765,51,16,0) = some P765L51S16O0.box := by decide +kernel
theorem sourceP765L65S4O0 : source (765,65,4,0) = some P765L65S4O0.box := by decide +kernel
theorem sourceP765L215S0O0 : source (765,215,0,0) = some P765L215S0O0.box := by decide +kernel
theorem sourceP765L215S1O0 : source (765,215,1,0) = some P765L215S1O0.box := by decide +kernel
theorem sourceP765L225S0O0 : source (765,225,0,0) = some P765L225S0O0.box := by decide +kernel
theorem sourceP765L225S2O0 : source (765,225,2,0) = some P765L225S2O0.box := by decide +kernel
theorem sourceP765L225S4O0 : source (765,225,4,0) = some P765L225S4O0.box := by decide +kernel
theorem sourceP765L225S5O0 : source (765,225,5,0) = some P765L225S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (765,51,2,0) ∨ k = (765,51,4,0) ∨ k = (765,51,5,0) ∨ k = (765,51,7,0) ∨ k = (765,51,8,0) ∨ k = (765,51,10,0) ∨ k = (765,51,14,0) ∨ k = (765,51,16,0) ∨ k = (765,65,4,0) ∨ k = (765,215,0,0) ∨ k = (765,215,1,0) ∨ k = (765,225,0,0) ∨ k = (765,225,2,0) ∨ k = (765,225,4,0) ∨ k = (765,225,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0765.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14
  · subst k
    have same : P765L51S2O0.box = b := Option.some.inj (sourceP765L51S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0001.rowP765L51S2O0 p w inside
  · subst k
    have same : P765L51S4O0.box = b := Option.some.inj (sourceP765L51S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0001.rowP765L51S4O0 p w inside
  · subst k
    have same : P765L51S5O0.box = b := Option.some.inj (sourceP765L51S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0001.rowP765L51S5O0 p w inside
  · subst k
    have same : P765L51S7O0.box = b := Option.some.inj (sourceP765L51S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0001.rowP765L51S7O0 p w inside
  · subst k
    have same : P765L51S8O0.box = b := Option.some.inj (sourceP765L51S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0001.rowP765L51S8O0 p w inside
  · subst k
    have same : P765L51S10O0.box = b := Option.some.inj (sourceP765L51S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0001.rowP765L51S10O0 p w inside
  · subst k
    have same : P765L51S14O0.box = b := Option.some.inj (sourceP765L51S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0001.rowP765L51S14O0 p w inside
  · subst k
    have same : P765L51S16O0.box = b := Option.some.inj (sourceP765L51S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0001.rowP765L51S16O0 p w inside
  · subst k
    have same : P765L65S4O0.box = b := Option.some.inj (sourceP765L65S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0001.rowP765L65S4O0 p w inside
  · subst k
    have same : P765L215S0O0.box = b := Option.some.inj (sourceP765L215S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0001.rowP765L215S0O0 p w inside
  · subst k
    have same : P765L215S1O0.box = b := Option.some.inj (sourceP765L215S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0001.rowP765L215S1O0 p w inside
  · subst k
    have same : P765L225S0O0.box = b := Option.some.inj (sourceP765L225S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0001.rowP765L225S0O0 p w inside
  · subst k
    have same : P765L225S2O0.box = b := Option.some.inj (sourceP765L225S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0001.rowP765L225S2O0 p w inside
  · subst k
    have same : P765L225S4O0.box = b := Option.some.inj (sourceP765L225S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0001.rowP765L225S4O0 p w inside
  · subst k
    have same : P765L225S5O0.box = b := Option.some.inj (sourceP765L225S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0765Block0001.rowP765L225S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0765Block0001
