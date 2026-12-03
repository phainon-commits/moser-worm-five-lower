import Cloud.Route.Crop.AppliedLinksPart0783Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,632,1,0),P783L632S1O0.box),((783,632,2,0),P783L632S2O0.box),((783,632,3,0),P783L632S3O0.box),((783,632,6,0),P783L632S6O0.box),((783,632,7,0),P783L632S7O0.box),((783,647,0,0),P783L647S0O0.box),((783,647,2,0),P783L647S2O0.box),((783,659,3,0),P783L659S3O0.box),((783,659,5,0),P783L659S5O0.box),((783,660,0,0),P783L660S0O0.box),((783,660,1,0),P783L660S1O0.box),((783,660,2,0),P783L660S2O0.box),((783,660,6,0),P783L660S6O0.box),((783,660,8,0),P783L660S8O0.box),((783,688,8,0),P783L688S8O0.box),((783,688,11,0),P783L688S11O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L632S1O0 : source (783,632,1,0) = some P783L632S1O0.box := by decide +kernel
theorem sourceP783L632S2O0 : source (783,632,2,0) = some P783L632S2O0.box := by decide +kernel
theorem sourceP783L632S3O0 : source (783,632,3,0) = some P783L632S3O0.box := by decide +kernel
theorem sourceP783L632S6O0 : source (783,632,6,0) = some P783L632S6O0.box := by decide +kernel
theorem sourceP783L632S7O0 : source (783,632,7,0) = some P783L632S7O0.box := by decide +kernel
theorem sourceP783L647S0O0 : source (783,647,0,0) = some P783L647S0O0.box := by decide +kernel
theorem sourceP783L647S2O0 : source (783,647,2,0) = some P783L647S2O0.box := by decide +kernel
theorem sourceP783L659S3O0 : source (783,659,3,0) = some P783L659S3O0.box := by decide +kernel
theorem sourceP783L659S5O0 : source (783,659,5,0) = some P783L659S5O0.box := by decide +kernel
theorem sourceP783L660S0O0 : source (783,660,0,0) = some P783L660S0O0.box := by decide +kernel
theorem sourceP783L660S1O0 : source (783,660,1,0) = some P783L660S1O0.box := by decide +kernel
theorem sourceP783L660S2O0 : source (783,660,2,0) = some P783L660S2O0.box := by decide +kernel
theorem sourceP783L660S6O0 : source (783,660,6,0) = some P783L660S6O0.box := by decide +kernel
theorem sourceP783L660S8O0 : source (783,660,8,0) = some P783L660S8O0.box := by decide +kernel
theorem sourceP783L688S8O0 : source (783,688,8,0) = some P783L688S8O0.box := by decide +kernel
theorem sourceP783L688S11O0 : source (783,688,11,0) = some P783L688S11O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,632,1,0) ∨ k = (783,632,2,0) ∨ k = (783,632,3,0) ∨ k = (783,632,6,0) ∨ k = (783,632,7,0) ∨ k = (783,647,0,0) ∨ k = (783,647,2,0) ∨ k = (783,659,3,0) ∨ k = (783,659,5,0) ∨ k = (783,660,0,0) ∨ k = (783,660,1,0) ∨ k = (783,660,2,0) ∨ k = (783,660,6,0) ∨ k = (783,660,8,0) ∨ k = (783,688,8,0) ∨ k = (783,688,11,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L632S1O0.box = b := Option.some.inj (sourceP783L632S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0004.rowP783L632S1O0 p w inside
  · subst k
    have same : P783L632S2O0.box = b := Option.some.inj (sourceP783L632S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0004.rowP783L632S2O0 p w inside
  · subst k
    have same : P783L632S3O0.box = b := Option.some.inj (sourceP783L632S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0004.rowP783L632S3O0 p w inside
  · subst k
    have same : P783L632S6O0.box = b := Option.some.inj (sourceP783L632S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0004.rowP783L632S6O0 p w inside
  · subst k
    have same : P783L632S7O0.box = b := Option.some.inj (sourceP783L632S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0004.rowP783L632S7O0 p w inside
  · subst k
    have same : P783L647S0O0.box = b := Option.some.inj (sourceP783L647S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0004.rowP783L647S0O0 p w inside
  · subst k
    have same : P783L647S2O0.box = b := Option.some.inj (sourceP783L647S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0004.rowP783L647S2O0 p w inside
  · subst k
    have same : P783L659S3O0.box = b := Option.some.inj (sourceP783L659S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0004.rowP783L659S3O0 p w inside
  · subst k
    have same : P783L659S5O0.box = b := Option.some.inj (sourceP783L659S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0004.rowP783L659S5O0 p w inside
  · subst k
    have same : P783L660S0O0.box = b := Option.some.inj (sourceP783L660S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0004.rowP783L660S0O0 p w inside
  · subst k
    have same : P783L660S1O0.box = b := Option.some.inj (sourceP783L660S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0004.rowP783L660S1O0 p w inside
  · subst k
    have same : P783L660S2O0.box = b := Option.some.inj (sourceP783L660S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0004.rowP783L660S2O0 p w inside
  · subst k
    have same : P783L660S6O0.box = b := Option.some.inj (sourceP783L660S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0004.rowP783L660S6O0 p w inside
  · subst k
    have same : P783L660S8O0.box = b := Option.some.inj (sourceP783L660S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0004.rowP783L660S8O0 p w inside
  · subst k
    have same : P783L688S8O0.box = b := Option.some.inj (sourceP783L688S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0004.rowP783L688S8O0 p w inside
  · subst k
    have same : P783L688S11O0.box = b := Option.some.inj (sourceP783L688S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0004.rowP783L688S11O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0004
