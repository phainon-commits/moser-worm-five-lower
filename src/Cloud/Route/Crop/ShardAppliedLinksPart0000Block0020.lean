import Cloud.Route.Crop.AppliedLinksPart0000Block0020
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0020
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,8599,16,0),P0L8599S16O0.box),((0,8599,20,0),P0L8599S20O0.box),((0,8599,21,0),P0L8599S21O0.box),((0,8599,22,0),P0L8599S22O0.box),((0,8606,0,0),P0L8606S0O0.box),((0,8606,1,0),P0L8606S1O0.box),((0,8606,2,0),P0L8606S2O0.box),((0,8606,3,0),P0L8606S3O0.box),((0,8606,4,0),P0L8606S4O0.box),((0,8617,0,0),P0L8617S0O0.box),((0,8617,1,0),P0L8617S1O0.box),((0,8617,2,0),P0L8617S2O0.box),((0,8617,3,0),P0L8617S3O0.box),((0,8617,4,0),P0L8617S4O0.box),((0,8623,1,0),P0L8623S1O0.box),((0,8623,2,0),P0L8623S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L8599S16O0 : source (0,8599,16,0) = some P0L8599S16O0.box := by decide +kernel
theorem sourceP0L8599S20O0 : source (0,8599,20,0) = some P0L8599S20O0.box := by decide +kernel
theorem sourceP0L8599S21O0 : source (0,8599,21,0) = some P0L8599S21O0.box := by decide +kernel
theorem sourceP0L8599S22O0 : source (0,8599,22,0) = some P0L8599S22O0.box := by decide +kernel
theorem sourceP0L8606S0O0 : source (0,8606,0,0) = some P0L8606S0O0.box := by decide +kernel
theorem sourceP0L8606S1O0 : source (0,8606,1,0) = some P0L8606S1O0.box := by decide +kernel
theorem sourceP0L8606S2O0 : source (0,8606,2,0) = some P0L8606S2O0.box := by decide +kernel
theorem sourceP0L8606S3O0 : source (0,8606,3,0) = some P0L8606S3O0.box := by decide +kernel
theorem sourceP0L8606S4O0 : source (0,8606,4,0) = some P0L8606S4O0.box := by decide +kernel
theorem sourceP0L8617S0O0 : source (0,8617,0,0) = some P0L8617S0O0.box := by decide +kernel
theorem sourceP0L8617S1O0 : source (0,8617,1,0) = some P0L8617S1O0.box := by decide +kernel
theorem sourceP0L8617S2O0 : source (0,8617,2,0) = some P0L8617S2O0.box := by decide +kernel
theorem sourceP0L8617S3O0 : source (0,8617,3,0) = some P0L8617S3O0.box := by decide +kernel
theorem sourceP0L8617S4O0 : source (0,8617,4,0) = some P0L8617S4O0.box := by decide +kernel
theorem sourceP0L8623S1O0 : source (0,8623,1,0) = some P0L8623S1O0.box := by decide +kernel
theorem sourceP0L8623S2O0 : source (0,8623,2,0) = some P0L8623S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,8599,16,0) ∨ k = (0,8599,20,0) ∨ k = (0,8599,21,0) ∨ k = (0,8599,22,0) ∨ k = (0,8606,0,0) ∨ k = (0,8606,1,0) ∨ k = (0,8606,2,0) ∨ k = (0,8606,3,0) ∨ k = (0,8606,4,0) ∨ k = (0,8617,0,0) ∨ k = (0,8617,1,0) ∨ k = (0,8617,2,0) ∨ k = (0,8617,3,0) ∨ k = (0,8617,4,0) ∨ k = (0,8623,1,0) ∨ k = (0,8623,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L8599S16O0.box = b := Option.some.inj (sourceP0L8599S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0020.rowP0L8599S16O0 p w inside
  · subst k
    have same : P0L8599S20O0.box = b := Option.some.inj (sourceP0L8599S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0020.rowP0L8599S20O0 p w inside
  · subst k
    have same : P0L8599S21O0.box = b := Option.some.inj (sourceP0L8599S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0020.rowP0L8599S21O0 p w inside
  · subst k
    have same : P0L8599S22O0.box = b := Option.some.inj (sourceP0L8599S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0020.rowP0L8599S22O0 p w inside
  · subst k
    have same : P0L8606S0O0.box = b := Option.some.inj (sourceP0L8606S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0020.rowP0L8606S0O0 p w inside
  · subst k
    have same : P0L8606S1O0.box = b := Option.some.inj (sourceP0L8606S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0020.rowP0L8606S1O0 p w inside
  · subst k
    have same : P0L8606S2O0.box = b := Option.some.inj (sourceP0L8606S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0020.rowP0L8606S2O0 p w inside
  · subst k
    have same : P0L8606S3O0.box = b := Option.some.inj (sourceP0L8606S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0020.rowP0L8606S3O0 p w inside
  · subst k
    have same : P0L8606S4O0.box = b := Option.some.inj (sourceP0L8606S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0020.rowP0L8606S4O0 p w inside
  · subst k
    have same : P0L8617S0O0.box = b := Option.some.inj (sourceP0L8617S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0020.rowP0L8617S0O0 p w inside
  · subst k
    have same : P0L8617S1O0.box = b := Option.some.inj (sourceP0L8617S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0020.rowP0L8617S1O0 p w inside
  · subst k
    have same : P0L8617S2O0.box = b := Option.some.inj (sourceP0L8617S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0020.rowP0L8617S2O0 p w inside
  · subst k
    have same : P0L8617S3O0.box = b := Option.some.inj (sourceP0L8617S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0020.rowP0L8617S3O0 p w inside
  · subst k
    have same : P0L8617S4O0.box = b := Option.some.inj (sourceP0L8617S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0020.rowP0L8617S4O0 p w inside
  · subst k
    have same : P0L8623S1O0.box = b := Option.some.inj (sourceP0L8623S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0020.rowP0L8623S1O0 p w inside
  · subst k
    have same : P0L8623S2O0.box = b := Option.some.inj (sourceP0L8623S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0020.rowP0L8623S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0020
