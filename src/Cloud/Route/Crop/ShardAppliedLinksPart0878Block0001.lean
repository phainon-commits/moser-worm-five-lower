import Cloud.Route.Crop.AppliedLinksPart0878Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0878Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((878,418,1,0),P878L418S1O0.box),((878,418,2,0),P878L418S2O0.box),((878,418,3,0),P878L418S3O0.box),((878,418,4,0),P878L418S4O0.box),((878,418,5,0),P878L418S5O0.box),((878,418,6,0),P878L418S6O0.box),((878,418,7,0),P878L418S7O0.box),((878,772,2,0),P878L772S2O0.box),((878,772,5,0),P878L772S5O0.box),((878,1079,0,0),P878L1079S0O0.box),((878,1222,4,0),P878L1222S4O0.box),((878,1222,5,0),P878L1222S5O0.box),((878,1222,7,0),P878L1222S7O0.box),((878,1222,14,0),P878L1222S14O0.box),((878,1267,0,0),P878L1267S0O0.box),((878,1267,2,0),P878L1267S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP878L418S1O0 : source (878,418,1,0) = some P878L418S1O0.box := by decide +kernel
theorem sourceP878L418S2O0 : source (878,418,2,0) = some P878L418S2O0.box := by decide +kernel
theorem sourceP878L418S3O0 : source (878,418,3,0) = some P878L418S3O0.box := by decide +kernel
theorem sourceP878L418S4O0 : source (878,418,4,0) = some P878L418S4O0.box := by decide +kernel
theorem sourceP878L418S5O0 : source (878,418,5,0) = some P878L418S5O0.box := by decide +kernel
theorem sourceP878L418S6O0 : source (878,418,6,0) = some P878L418S6O0.box := by decide +kernel
theorem sourceP878L418S7O0 : source (878,418,7,0) = some P878L418S7O0.box := by decide +kernel
theorem sourceP878L772S2O0 : source (878,772,2,0) = some P878L772S2O0.box := by decide +kernel
theorem sourceP878L772S5O0 : source (878,772,5,0) = some P878L772S5O0.box := by decide +kernel
theorem sourceP878L1079S0O0 : source (878,1079,0,0) = some P878L1079S0O0.box := by decide +kernel
theorem sourceP878L1222S4O0 : source (878,1222,4,0) = some P878L1222S4O0.box := by decide +kernel
theorem sourceP878L1222S5O0 : source (878,1222,5,0) = some P878L1222S5O0.box := by decide +kernel
theorem sourceP878L1222S7O0 : source (878,1222,7,0) = some P878L1222S7O0.box := by decide +kernel
theorem sourceP878L1222S14O0 : source (878,1222,14,0) = some P878L1222S14O0.box := by decide +kernel
theorem sourceP878L1267S0O0 : source (878,1267,0,0) = some P878L1267S0O0.box := by decide +kernel
theorem sourceP878L1267S2O0 : source (878,1267,2,0) = some P878L1267S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (878,418,1,0) ∨ k = (878,418,2,0) ∨ k = (878,418,3,0) ∨ k = (878,418,4,0) ∨ k = (878,418,5,0) ∨ k = (878,418,6,0) ∨ k = (878,418,7,0) ∨ k = (878,772,2,0) ∨ k = (878,772,5,0) ∨ k = (878,1079,0,0) ∨ k = (878,1222,4,0) ∨ k = (878,1222,5,0) ∨ k = (878,1222,7,0) ∨ k = (878,1222,14,0) ∨ k = (878,1267,0,0) ∨ k = (878,1267,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0878.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P878L418S1O0.box = b := Option.some.inj (sourceP878L418S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0001.rowP878L418S1O0 p w inside
  · subst k
    have same : P878L418S2O0.box = b := Option.some.inj (sourceP878L418S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0001.rowP878L418S2O0 p w inside
  · subst k
    have same : P878L418S3O0.box = b := Option.some.inj (sourceP878L418S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0001.rowP878L418S3O0 p w inside
  · subst k
    have same : P878L418S4O0.box = b := Option.some.inj (sourceP878L418S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0001.rowP878L418S4O0 p w inside
  · subst k
    have same : P878L418S5O0.box = b := Option.some.inj (sourceP878L418S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0001.rowP878L418S5O0 p w inside
  · subst k
    have same : P878L418S6O0.box = b := Option.some.inj (sourceP878L418S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0001.rowP878L418S6O0 p w inside
  · subst k
    have same : P878L418S7O0.box = b := Option.some.inj (sourceP878L418S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0001.rowP878L418S7O0 p w inside
  · subst k
    have same : P878L772S2O0.box = b := Option.some.inj (sourceP878L772S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0001.rowP878L772S2O0 p w inside
  · subst k
    have same : P878L772S5O0.box = b := Option.some.inj (sourceP878L772S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0001.rowP878L772S5O0 p w inside
  · subst k
    have same : P878L1079S0O0.box = b := Option.some.inj (sourceP878L1079S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0001.rowP878L1079S0O0 p w inside
  · subst k
    have same : P878L1222S4O0.box = b := Option.some.inj (sourceP878L1222S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0001.rowP878L1222S4O0 p w inside
  · subst k
    have same : P878L1222S5O0.box = b := Option.some.inj (sourceP878L1222S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0001.rowP878L1222S5O0 p w inside
  · subst k
    have same : P878L1222S7O0.box = b := Option.some.inj (sourceP878L1222S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0001.rowP878L1222S7O0 p w inside
  · subst k
    have same : P878L1222S14O0.box = b := Option.some.inj (sourceP878L1222S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0001.rowP878L1222S14O0 p w inside
  · subst k
    have same : P878L1267S0O0.box = b := Option.some.inj (sourceP878L1267S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0001.rowP878L1267S0O0 p w inside
  · subst k
    have same : P878L1267S2O0.box = b := Option.some.inj (sourceP878L1267S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0001.rowP878L1267S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0878Block0001
