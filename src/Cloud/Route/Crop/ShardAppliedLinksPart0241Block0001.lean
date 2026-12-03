import Cloud.Route.Crop.AppliedLinksPart0241Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0241Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((241,147,1,0),P241L147S1O0.box),((241,147,3,0),P241L147S3O0.box),((241,147,4,0),P241L147S4O0.box),((241,147,7,0),P241L147S7O0.box),((241,147,8,0),P241L147S8O0.box),((241,147,9,0),P241L147S9O0.box),((241,147,10,0),P241L147S10O0.box),((241,153,0,0),P241L153S0O0.box),((241,158,0,0),P241L158S0O0.box),((241,158,1,0),P241L158S1O0.box),((241,158,2,0),P241L158S2O0.box),((241,158,3,0),P241L158S3O0.box),((241,158,4,0),P241L158S4O0.box),((241,158,7,0),P241L158S7O0.box),((241,158,10,0),P241L158S10O0.box),((241,178,0,0),P241L178S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP241L147S1O0 : source (241,147,1,0) = some P241L147S1O0.box := by decide +kernel
theorem sourceP241L147S3O0 : source (241,147,3,0) = some P241L147S3O0.box := by decide +kernel
theorem sourceP241L147S4O0 : source (241,147,4,0) = some P241L147S4O0.box := by decide +kernel
theorem sourceP241L147S7O0 : source (241,147,7,0) = some P241L147S7O0.box := by decide +kernel
theorem sourceP241L147S8O0 : source (241,147,8,0) = some P241L147S8O0.box := by decide +kernel
theorem sourceP241L147S9O0 : source (241,147,9,0) = some P241L147S9O0.box := by decide +kernel
theorem sourceP241L147S10O0 : source (241,147,10,0) = some P241L147S10O0.box := by decide +kernel
theorem sourceP241L153S0O0 : source (241,153,0,0) = some P241L153S0O0.box := by decide +kernel
theorem sourceP241L158S0O0 : source (241,158,0,0) = some P241L158S0O0.box := by decide +kernel
theorem sourceP241L158S1O0 : source (241,158,1,0) = some P241L158S1O0.box := by decide +kernel
theorem sourceP241L158S2O0 : source (241,158,2,0) = some P241L158S2O0.box := by decide +kernel
theorem sourceP241L158S3O0 : source (241,158,3,0) = some P241L158S3O0.box := by decide +kernel
theorem sourceP241L158S4O0 : source (241,158,4,0) = some P241L158S4O0.box := by decide +kernel
theorem sourceP241L158S7O0 : source (241,158,7,0) = some P241L158S7O0.box := by decide +kernel
theorem sourceP241L158S10O0 : source (241,158,10,0) = some P241L158S10O0.box := by decide +kernel
theorem sourceP241L178S0O0 : source (241,178,0,0) = some P241L178S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (241,147,1,0) ∨ k = (241,147,3,0) ∨ k = (241,147,4,0) ∨ k = (241,147,7,0) ∨ k = (241,147,8,0) ∨ k = (241,147,9,0) ∨ k = (241,147,10,0) ∨ k = (241,153,0,0) ∨ k = (241,158,0,0) ∨ k = (241,158,1,0) ∨ k = (241,158,2,0) ∨ k = (241,158,3,0) ∨ k = (241,158,4,0) ∨ k = (241,158,7,0) ∨ k = (241,158,10,0) ∨ k = (241,178,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0241.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P241L147S1O0.box = b := Option.some.inj (sourceP241L147S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0001.rowP241L147S1O0 p w inside
  · subst k
    have same : P241L147S3O0.box = b := Option.some.inj (sourceP241L147S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0001.rowP241L147S3O0 p w inside
  · subst k
    have same : P241L147S4O0.box = b := Option.some.inj (sourceP241L147S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0001.rowP241L147S4O0 p w inside
  · subst k
    have same : P241L147S7O0.box = b := Option.some.inj (sourceP241L147S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0001.rowP241L147S7O0 p w inside
  · subst k
    have same : P241L147S8O0.box = b := Option.some.inj (sourceP241L147S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0001.rowP241L147S8O0 p w inside
  · subst k
    have same : P241L147S9O0.box = b := Option.some.inj (sourceP241L147S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0001.rowP241L147S9O0 p w inside
  · subst k
    have same : P241L147S10O0.box = b := Option.some.inj (sourceP241L147S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0001.rowP241L147S10O0 p w inside
  · subst k
    have same : P241L153S0O0.box = b := Option.some.inj (sourceP241L153S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0001.rowP241L153S0O0 p w inside
  · subst k
    have same : P241L158S0O0.box = b := Option.some.inj (sourceP241L158S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0001.rowP241L158S0O0 p w inside
  · subst k
    have same : P241L158S1O0.box = b := Option.some.inj (sourceP241L158S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0001.rowP241L158S1O0 p w inside
  · subst k
    have same : P241L158S2O0.box = b := Option.some.inj (sourceP241L158S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0001.rowP241L158S2O0 p w inside
  · subst k
    have same : P241L158S3O0.box = b := Option.some.inj (sourceP241L158S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0001.rowP241L158S3O0 p w inside
  · subst k
    have same : P241L158S4O0.box = b := Option.some.inj (sourceP241L158S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0001.rowP241L158S4O0 p w inside
  · subst k
    have same : P241L158S7O0.box = b := Option.some.inj (sourceP241L158S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0001.rowP241L158S7O0 p w inside
  · subst k
    have same : P241L158S10O0.box = b := Option.some.inj (sourceP241L158S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0001.rowP241L158S10O0 p w inside
  · subst k
    have same : P241L178S0O0.box = b := Option.some.inj (sourceP241L178S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0001.rowP241L178S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0241Block0001
