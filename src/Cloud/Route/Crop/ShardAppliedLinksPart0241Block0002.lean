import Cloud.Route.Crop.AppliedLinksPart0241Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0241Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((241,178,1,0),P241L178S1O0.box),((241,178,2,0),P241L178S2O0.box),((241,182,0,0),P241L182S0O0.box),((241,182,1,0),P241L182S1O0.box),((241,182,2,0),P241L182S2O0.box),((241,182,3,0),P241L182S3O0.box),((241,182,4,0),P241L182S4O0.box),((241,182,5,0),P241L182S5O0.box),((241,182,8,0),P241L182S8O0.box),((241,182,9,0),P241L182S9O0.box),((241,185,0,0),P241L185S0O0.box),((241,185,7,0),P241L185S7O0.box),((241,194,5,0),P241L194S5O0.box),((241,194,9,0),P241L194S9O0.box),((241,194,10,0),P241L194S10O0.box),((241,229,0,0),P241L229S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP241L178S1O0 : source (241,178,1,0) = some P241L178S1O0.box := by decide +kernel
theorem sourceP241L178S2O0 : source (241,178,2,0) = some P241L178S2O0.box := by decide +kernel
theorem sourceP241L182S0O0 : source (241,182,0,0) = some P241L182S0O0.box := by decide +kernel
theorem sourceP241L182S1O0 : source (241,182,1,0) = some P241L182S1O0.box := by decide +kernel
theorem sourceP241L182S2O0 : source (241,182,2,0) = some P241L182S2O0.box := by decide +kernel
theorem sourceP241L182S3O0 : source (241,182,3,0) = some P241L182S3O0.box := by decide +kernel
theorem sourceP241L182S4O0 : source (241,182,4,0) = some P241L182S4O0.box := by decide +kernel
theorem sourceP241L182S5O0 : source (241,182,5,0) = some P241L182S5O0.box := by decide +kernel
theorem sourceP241L182S8O0 : source (241,182,8,0) = some P241L182S8O0.box := by decide +kernel
theorem sourceP241L182S9O0 : source (241,182,9,0) = some P241L182S9O0.box := by decide +kernel
theorem sourceP241L185S0O0 : source (241,185,0,0) = some P241L185S0O0.box := by decide +kernel
theorem sourceP241L185S7O0 : source (241,185,7,0) = some P241L185S7O0.box := by decide +kernel
theorem sourceP241L194S5O0 : source (241,194,5,0) = some P241L194S5O0.box := by decide +kernel
theorem sourceP241L194S9O0 : source (241,194,9,0) = some P241L194S9O0.box := by decide +kernel
theorem sourceP241L194S10O0 : source (241,194,10,0) = some P241L194S10O0.box := by decide +kernel
theorem sourceP241L229S0O0 : source (241,229,0,0) = some P241L229S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (241,178,1,0) ∨ k = (241,178,2,0) ∨ k = (241,182,0,0) ∨ k = (241,182,1,0) ∨ k = (241,182,2,0) ∨ k = (241,182,3,0) ∨ k = (241,182,4,0) ∨ k = (241,182,5,0) ∨ k = (241,182,8,0) ∨ k = (241,182,9,0) ∨ k = (241,185,0,0) ∨ k = (241,185,7,0) ∨ k = (241,194,5,0) ∨ k = (241,194,9,0) ∨ k = (241,194,10,0) ∨ k = (241,229,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0241.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P241L178S1O0.box = b := Option.some.inj (sourceP241L178S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0002.rowP241L178S1O0 p w inside
  · subst k
    have same : P241L178S2O0.box = b := Option.some.inj (sourceP241L178S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0002.rowP241L178S2O0 p w inside
  · subst k
    have same : P241L182S0O0.box = b := Option.some.inj (sourceP241L182S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0002.rowP241L182S0O0 p w inside
  · subst k
    have same : P241L182S1O0.box = b := Option.some.inj (sourceP241L182S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0002.rowP241L182S1O0 p w inside
  · subst k
    have same : P241L182S2O0.box = b := Option.some.inj (sourceP241L182S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0002.rowP241L182S2O0 p w inside
  · subst k
    have same : P241L182S3O0.box = b := Option.some.inj (sourceP241L182S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0002.rowP241L182S3O0 p w inside
  · subst k
    have same : P241L182S4O0.box = b := Option.some.inj (sourceP241L182S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0002.rowP241L182S4O0 p w inside
  · subst k
    have same : P241L182S5O0.box = b := Option.some.inj (sourceP241L182S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0002.rowP241L182S5O0 p w inside
  · subst k
    have same : P241L182S8O0.box = b := Option.some.inj (sourceP241L182S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0002.rowP241L182S8O0 p w inside
  · subst k
    have same : P241L182S9O0.box = b := Option.some.inj (sourceP241L182S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0002.rowP241L182S9O0 p w inside
  · subst k
    have same : P241L185S0O0.box = b := Option.some.inj (sourceP241L185S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0002.rowP241L185S0O0 p w inside
  · subst k
    have same : P241L185S7O0.box = b := Option.some.inj (sourceP241L185S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0002.rowP241L185S7O0 p w inside
  · subst k
    have same : P241L194S5O0.box = b := Option.some.inj (sourceP241L194S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0002.rowP241L194S5O0 p w inside
  · subst k
    have same : P241L194S9O0.box = b := Option.some.inj (sourceP241L194S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0002.rowP241L194S9O0 p w inside
  · subst k
    have same : P241L194S10O0.box = b := Option.some.inj (sourceP241L194S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0002.rowP241L194S10O0 p w inside
  · subst k
    have same : P241L229S0O0.box = b := Option.some.inj (sourceP241L229S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0002.rowP241L229S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0241Block0002
