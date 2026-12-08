import Cloud.Route.Crop.AppliedLinksPart0783Block0050
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0050
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,6498,1,0),P783L6498S1O0.box),((783,6498,2,0),P783L6498S2O0.box),((783,6507,0,0),P783L6507S0O0.box),((783,6507,2,0),P783L6507S2O0.box),((783,6522,0,0),P783L6522S0O0.box),((783,6522,1,0),P783L6522S1O0.box),((783,6522,2,0),P783L6522S2O0.box),((783,6522,3,0),P783L6522S3O0.box),((783,6522,4,0),P783L6522S4O0.box),((783,6522,6,0),P783L6522S6O0.box),((783,6522,7,0),P783L6522S7O0.box),((783,6522,8,0),P783L6522S8O0.box),((783,6522,9,0),P783L6522S9O0.box),((783,6522,10,0),P783L6522S10O0.box),((783,6522,13,0),P783L6522S13O0.box),((783,6522,14,0),P783L6522S14O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L6498S1O0 : source (783,6498,1,0) = some P783L6498S1O0.box := by decide +kernel
theorem sourceP783L6498S2O0 : source (783,6498,2,0) = some P783L6498S2O0.box := by decide +kernel
theorem sourceP783L6507S0O0 : source (783,6507,0,0) = some P783L6507S0O0.box := by decide +kernel
theorem sourceP783L6507S2O0 : source (783,6507,2,0) = some P783L6507S2O0.box := by decide +kernel
theorem sourceP783L6522S0O0 : source (783,6522,0,0) = some P783L6522S0O0.box := by decide +kernel
theorem sourceP783L6522S1O0 : source (783,6522,1,0) = some P783L6522S1O0.box := by decide +kernel
theorem sourceP783L6522S2O0 : source (783,6522,2,0) = some P783L6522S2O0.box := by decide +kernel
theorem sourceP783L6522S3O0 : source (783,6522,3,0) = some P783L6522S3O0.box := by decide +kernel
theorem sourceP783L6522S4O0 : source (783,6522,4,0) = some P783L6522S4O0.box := by decide +kernel
theorem sourceP783L6522S6O0 : source (783,6522,6,0) = some P783L6522S6O0.box := by decide +kernel
theorem sourceP783L6522S7O0 : source (783,6522,7,0) = some P783L6522S7O0.box := by decide +kernel
theorem sourceP783L6522S8O0 : source (783,6522,8,0) = some P783L6522S8O0.box := by decide +kernel
theorem sourceP783L6522S9O0 : source (783,6522,9,0) = some P783L6522S9O0.box := by decide +kernel
theorem sourceP783L6522S10O0 : source (783,6522,10,0) = some P783L6522S10O0.box := by decide +kernel
theorem sourceP783L6522S13O0 : source (783,6522,13,0) = some P783L6522S13O0.box := by decide +kernel
theorem sourceP783L6522S14O0 : source (783,6522,14,0) = some P783L6522S14O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,6498,1,0) ∨ k = (783,6498,2,0) ∨ k = (783,6507,0,0) ∨ k = (783,6507,2,0) ∨ k = (783,6522,0,0) ∨ k = (783,6522,1,0) ∨ k = (783,6522,2,0) ∨ k = (783,6522,3,0) ∨ k = (783,6522,4,0) ∨ k = (783,6522,6,0) ∨ k = (783,6522,7,0) ∨ k = (783,6522,8,0) ∨ k = (783,6522,9,0) ∨ k = (783,6522,10,0) ∨ k = (783,6522,13,0) ∨ k = (783,6522,14,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L6498S1O0.box = b := Option.some.inj (sourceP783L6498S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0050.rowP783L6498S1O0 p w inside
  · subst k
    have same : P783L6498S2O0.box = b := Option.some.inj (sourceP783L6498S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0050.rowP783L6498S2O0 p w inside
  · subst k
    have same : P783L6507S0O0.box = b := Option.some.inj (sourceP783L6507S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0050.rowP783L6507S0O0 p w inside
  · subst k
    have same : P783L6507S2O0.box = b := Option.some.inj (sourceP783L6507S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0050.rowP783L6507S2O0 p w inside
  · subst k
    have same : P783L6522S0O0.box = b := Option.some.inj (sourceP783L6522S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0050.rowP783L6522S0O0 p w inside
  · subst k
    have same : P783L6522S1O0.box = b := Option.some.inj (sourceP783L6522S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0050.rowP783L6522S1O0 p w inside
  · subst k
    have same : P783L6522S2O0.box = b := Option.some.inj (sourceP783L6522S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0050.rowP783L6522S2O0 p w inside
  · subst k
    have same : P783L6522S3O0.box = b := Option.some.inj (sourceP783L6522S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0050.rowP783L6522S3O0 p w inside
  · subst k
    have same : P783L6522S4O0.box = b := Option.some.inj (sourceP783L6522S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0050.rowP783L6522S4O0 p w inside
  · subst k
    have same : P783L6522S6O0.box = b := Option.some.inj (sourceP783L6522S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0050.rowP783L6522S6O0 p w inside
  · subst k
    have same : P783L6522S7O0.box = b := Option.some.inj (sourceP783L6522S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0050.rowP783L6522S7O0 p w inside
  · subst k
    have same : P783L6522S8O0.box = b := Option.some.inj (sourceP783L6522S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0050.rowP783L6522S8O0 p w inside
  · subst k
    have same : P783L6522S9O0.box = b := Option.some.inj (sourceP783L6522S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0050.rowP783L6522S9O0 p w inside
  · subst k
    have same : P783L6522S10O0.box = b := Option.some.inj (sourceP783L6522S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0050.rowP783L6522S10O0 p w inside
  · subst k
    have same : P783L6522S13O0.box = b := Option.some.inj (sourceP783L6522S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0050.rowP783L6522S13O0 p w inside
  · subst k
    have same : P783L6522S14O0.box = b := Option.some.inj (sourceP783L6522S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0050.rowP783L6522S14O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0050
