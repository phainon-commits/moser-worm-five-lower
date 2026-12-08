import Cloud.Route.Crop.AppliedLinksPart0241Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0241Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((241,125,0,0),P241L125S0O0.box),((241,125,1,0),P241L125S1O0.box),((241,125,2,0),P241L125S2O0.box),((241,125,3,0),P241L125S3O0.box),((241,125,4,0),P241L125S4O0.box),((241,125,5,0),P241L125S5O0.box),((241,125,7,0),P241L125S7O0.box),((241,138,0,0),P241L138S0O0.box),((241,138,1,0),P241L138S1O0.box),((241,144,0,0),P241L144S0O0.box),((241,144,1,0),P241L144S1O0.box),((241,144,2,0),P241L144S2O0.box),((241,144,3,0),P241L144S3O0.box),((241,144,4,0),P241L144S4O0.box),((241,144,5,0),P241L144S5O0.box),((241,147,0,0),P241L147S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP241L125S0O0 : source (241,125,0,0) = some P241L125S0O0.box := by decide +kernel
theorem sourceP241L125S1O0 : source (241,125,1,0) = some P241L125S1O0.box := by decide +kernel
theorem sourceP241L125S2O0 : source (241,125,2,0) = some P241L125S2O0.box := by decide +kernel
theorem sourceP241L125S3O0 : source (241,125,3,0) = some P241L125S3O0.box := by decide +kernel
theorem sourceP241L125S4O0 : source (241,125,4,0) = some P241L125S4O0.box := by decide +kernel
theorem sourceP241L125S5O0 : source (241,125,5,0) = some P241L125S5O0.box := by decide +kernel
theorem sourceP241L125S7O0 : source (241,125,7,0) = some P241L125S7O0.box := by decide +kernel
theorem sourceP241L138S0O0 : source (241,138,0,0) = some P241L138S0O0.box := by decide +kernel
theorem sourceP241L138S1O0 : source (241,138,1,0) = some P241L138S1O0.box := by decide +kernel
theorem sourceP241L144S0O0 : source (241,144,0,0) = some P241L144S0O0.box := by decide +kernel
theorem sourceP241L144S1O0 : source (241,144,1,0) = some P241L144S1O0.box := by decide +kernel
theorem sourceP241L144S2O0 : source (241,144,2,0) = some P241L144S2O0.box := by decide +kernel
theorem sourceP241L144S3O0 : source (241,144,3,0) = some P241L144S3O0.box := by decide +kernel
theorem sourceP241L144S4O0 : source (241,144,4,0) = some P241L144S4O0.box := by decide +kernel
theorem sourceP241L144S5O0 : source (241,144,5,0) = some P241L144S5O0.box := by decide +kernel
theorem sourceP241L147S0O0 : source (241,147,0,0) = some P241L147S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (241,125,0,0) ∨ k = (241,125,1,0) ∨ k = (241,125,2,0) ∨ k = (241,125,3,0) ∨ k = (241,125,4,0) ∨ k = (241,125,5,0) ∨ k = (241,125,7,0) ∨ k = (241,138,0,0) ∨ k = (241,138,1,0) ∨ k = (241,144,0,0) ∨ k = (241,144,1,0) ∨ k = (241,144,2,0) ∨ k = (241,144,3,0) ∨ k = (241,144,4,0) ∨ k = (241,144,5,0) ∨ k = (241,147,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0241.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P241L125S0O0.box = b := Option.some.inj (sourceP241L125S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0000.rowP241L125S0O0 p w inside
  · subst k
    have same : P241L125S1O0.box = b := Option.some.inj (sourceP241L125S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0000.rowP241L125S1O0 p w inside
  · subst k
    have same : P241L125S2O0.box = b := Option.some.inj (sourceP241L125S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0000.rowP241L125S2O0 p w inside
  · subst k
    have same : P241L125S3O0.box = b := Option.some.inj (sourceP241L125S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0000.rowP241L125S3O0 p w inside
  · subst k
    have same : P241L125S4O0.box = b := Option.some.inj (sourceP241L125S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0000.rowP241L125S4O0 p w inside
  · subst k
    have same : P241L125S5O0.box = b := Option.some.inj (sourceP241L125S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0000.rowP241L125S5O0 p w inside
  · subst k
    have same : P241L125S7O0.box = b := Option.some.inj (sourceP241L125S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0000.rowP241L125S7O0 p w inside
  · subst k
    have same : P241L138S0O0.box = b := Option.some.inj (sourceP241L138S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0000.rowP241L138S0O0 p w inside
  · subst k
    have same : P241L138S1O0.box = b := Option.some.inj (sourceP241L138S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0000.rowP241L138S1O0 p w inside
  · subst k
    have same : P241L144S0O0.box = b := Option.some.inj (sourceP241L144S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0000.rowP241L144S0O0 p w inside
  · subst k
    have same : P241L144S1O0.box = b := Option.some.inj (sourceP241L144S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0000.rowP241L144S1O0 p w inside
  · subst k
    have same : P241L144S2O0.box = b := Option.some.inj (sourceP241L144S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0000.rowP241L144S2O0 p w inside
  · subst k
    have same : P241L144S3O0.box = b := Option.some.inj (sourceP241L144S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0000.rowP241L144S3O0 p w inside
  · subst k
    have same : P241L144S4O0.box = b := Option.some.inj (sourceP241L144S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0000.rowP241L144S4O0 p w inside
  · subst k
    have same : P241L144S5O0.box = b := Option.some.inj (sourceP241L144S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0000.rowP241L144S5O0 p w inside
  · subst k
    have same : P241L147S0O0.box = b := Option.some.inj (sourceP241L147S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0241Block0000.rowP241L147S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0241Block0000
