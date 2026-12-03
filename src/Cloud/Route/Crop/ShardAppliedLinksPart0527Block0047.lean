import Cloud.Route.Crop.AppliedLinksPart0527Block0047
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0047
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,4222,2,0),P527L4222S2O0.box),((527,4222,3,0),P527L4222S3O0.box),((527,4222,6,0),P527L4222S6O0.box),((527,4239,0,0),P527L4239S0O0.box),((527,4239,1,0),P527L4239S1O0.box),((527,4239,3,0),P527L4239S3O0.box),((527,4239,4,0),P527L4239S4O0.box),((527,4239,5,0),P527L4239S5O0.box),((527,4239,6,0),P527L4239S6O0.box),((527,4239,8,0),P527L4239S8O0.box),((527,4239,10,0),P527L4239S10O0.box),((527,4239,15,0),P527L4239S15O0.box),((527,4239,16,0),P527L4239S16O0.box),((527,4239,17,0),P527L4239S17O0.box),((527,4239,18,0),P527L4239S18O0.box),((527,4239,19,0),P527L4239S19O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L4222S2O0 : source (527,4222,2,0) = some P527L4222S2O0.box := by decide +kernel
theorem sourceP527L4222S3O0 : source (527,4222,3,0) = some P527L4222S3O0.box := by decide +kernel
theorem sourceP527L4222S6O0 : source (527,4222,6,0) = some P527L4222S6O0.box := by decide +kernel
theorem sourceP527L4239S0O0 : source (527,4239,0,0) = some P527L4239S0O0.box := by decide +kernel
theorem sourceP527L4239S1O0 : source (527,4239,1,0) = some P527L4239S1O0.box := by decide +kernel
theorem sourceP527L4239S3O0 : source (527,4239,3,0) = some P527L4239S3O0.box := by decide +kernel
theorem sourceP527L4239S4O0 : source (527,4239,4,0) = some P527L4239S4O0.box := by decide +kernel
theorem sourceP527L4239S5O0 : source (527,4239,5,0) = some P527L4239S5O0.box := by decide +kernel
theorem sourceP527L4239S6O0 : source (527,4239,6,0) = some P527L4239S6O0.box := by decide +kernel
theorem sourceP527L4239S8O0 : source (527,4239,8,0) = some P527L4239S8O0.box := by decide +kernel
theorem sourceP527L4239S10O0 : source (527,4239,10,0) = some P527L4239S10O0.box := by decide +kernel
theorem sourceP527L4239S15O0 : source (527,4239,15,0) = some P527L4239S15O0.box := by decide +kernel
theorem sourceP527L4239S16O0 : source (527,4239,16,0) = some P527L4239S16O0.box := by decide +kernel
theorem sourceP527L4239S17O0 : source (527,4239,17,0) = some P527L4239S17O0.box := by decide +kernel
theorem sourceP527L4239S18O0 : source (527,4239,18,0) = some P527L4239S18O0.box := by decide +kernel
theorem sourceP527L4239S19O0 : source (527,4239,19,0) = some P527L4239S19O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,4222,2,0) ∨ k = (527,4222,3,0) ∨ k = (527,4222,6,0) ∨ k = (527,4239,0,0) ∨ k = (527,4239,1,0) ∨ k = (527,4239,3,0) ∨ k = (527,4239,4,0) ∨ k = (527,4239,5,0) ∨ k = (527,4239,6,0) ∨ k = (527,4239,8,0) ∨ k = (527,4239,10,0) ∨ k = (527,4239,15,0) ∨ k = (527,4239,16,0) ∨ k = (527,4239,17,0) ∨ k = (527,4239,18,0) ∨ k = (527,4239,19,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L4222S2O0.box = b := Option.some.inj (sourceP527L4222S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0047.rowP527L4222S2O0 p w inside
  · subst k
    have same : P527L4222S3O0.box = b := Option.some.inj (sourceP527L4222S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0047.rowP527L4222S3O0 p w inside
  · subst k
    have same : P527L4222S6O0.box = b := Option.some.inj (sourceP527L4222S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0047.rowP527L4222S6O0 p w inside
  · subst k
    have same : P527L4239S0O0.box = b := Option.some.inj (sourceP527L4239S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0047.rowP527L4239S0O0 p w inside
  · subst k
    have same : P527L4239S1O0.box = b := Option.some.inj (sourceP527L4239S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0047.rowP527L4239S1O0 p w inside
  · subst k
    have same : P527L4239S3O0.box = b := Option.some.inj (sourceP527L4239S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0047.rowP527L4239S3O0 p w inside
  · subst k
    have same : P527L4239S4O0.box = b := Option.some.inj (sourceP527L4239S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0047.rowP527L4239S4O0 p w inside
  · subst k
    have same : P527L4239S5O0.box = b := Option.some.inj (sourceP527L4239S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0047.rowP527L4239S5O0 p w inside
  · subst k
    have same : P527L4239S6O0.box = b := Option.some.inj (sourceP527L4239S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0047.rowP527L4239S6O0 p w inside
  · subst k
    have same : P527L4239S8O0.box = b := Option.some.inj (sourceP527L4239S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0047.rowP527L4239S8O0 p w inside
  · subst k
    have same : P527L4239S10O0.box = b := Option.some.inj (sourceP527L4239S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0047.rowP527L4239S10O0 p w inside
  · subst k
    have same : P527L4239S15O0.box = b := Option.some.inj (sourceP527L4239S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0047.rowP527L4239S15O0 p w inside
  · subst k
    have same : P527L4239S16O0.box = b := Option.some.inj (sourceP527L4239S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0047.rowP527L4239S16O0 p w inside
  · subst k
    have same : P527L4239S17O0.box = b := Option.some.inj (sourceP527L4239S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0047.rowP527L4239S17O0 p w inside
  · subst k
    have same : P527L4239S18O0.box = b := Option.some.inj (sourceP527L4239S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0047.rowP527L4239S18O0 p w inside
  · subst k
    have same : P527L4239S19O0.box = b := Option.some.inj (sourceP527L4239S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0047.rowP527L4239S19O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0047
