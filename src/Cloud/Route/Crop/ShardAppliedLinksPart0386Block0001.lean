import Cloud.Route.Crop.AppliedLinksPart0386Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0386Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((386,979,2,0),P386L979S2O0.box),((386,979,3,0),P386L979S3O0.box),((386,979,4,0),P386L979S4O0.box),((386,979,5,0),P386L979S5O0.box),((386,979,6,0),P386L979S6O0.box),((386,979,11,0),P386L979S11O0.box),((386,979,14,0),P386L979S14O0.box),((386,979,15,0),P386L979S15O0.box),((386,979,16,0),P386L979S16O0.box),((386,979,17,0),P386L979S17O0.box),((386,979,20,0),P386L979S20O0.box),((386,979,21,0),P386L979S21O0.box),((386,979,22,0),P386L979S22O0.box),((386,992,0,0),P386L992S0O0.box),((386,992,1,0),P386L992S1O0.box),((386,992,2,0),P386L992S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP386L979S2O0 : source (386,979,2,0) = some P386L979S2O0.box := by decide +kernel
theorem sourceP386L979S3O0 : source (386,979,3,0) = some P386L979S3O0.box := by decide +kernel
theorem sourceP386L979S4O0 : source (386,979,4,0) = some P386L979S4O0.box := by decide +kernel
theorem sourceP386L979S5O0 : source (386,979,5,0) = some P386L979S5O0.box := by decide +kernel
theorem sourceP386L979S6O0 : source (386,979,6,0) = some P386L979S6O0.box := by decide +kernel
theorem sourceP386L979S11O0 : source (386,979,11,0) = some P386L979S11O0.box := by decide +kernel
theorem sourceP386L979S14O0 : source (386,979,14,0) = some P386L979S14O0.box := by decide +kernel
theorem sourceP386L979S15O0 : source (386,979,15,0) = some P386L979S15O0.box := by decide +kernel
theorem sourceP386L979S16O0 : source (386,979,16,0) = some P386L979S16O0.box := by decide +kernel
theorem sourceP386L979S17O0 : source (386,979,17,0) = some P386L979S17O0.box := by decide +kernel
theorem sourceP386L979S20O0 : source (386,979,20,0) = some P386L979S20O0.box := by decide +kernel
theorem sourceP386L979S21O0 : source (386,979,21,0) = some P386L979S21O0.box := by decide +kernel
theorem sourceP386L979S22O0 : source (386,979,22,0) = some P386L979S22O0.box := by decide +kernel
theorem sourceP386L992S0O0 : source (386,992,0,0) = some P386L992S0O0.box := by decide +kernel
theorem sourceP386L992S1O0 : source (386,992,1,0) = some P386L992S1O0.box := by decide +kernel
theorem sourceP386L992S2O0 : source (386,992,2,0) = some P386L992S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (386,979,2,0) ∨ k = (386,979,3,0) ∨ k = (386,979,4,0) ∨ k = (386,979,5,0) ∨ k = (386,979,6,0) ∨ k = (386,979,11,0) ∨ k = (386,979,14,0) ∨ k = (386,979,15,0) ∨ k = (386,979,16,0) ∨ k = (386,979,17,0) ∨ k = (386,979,20,0) ∨ k = (386,979,21,0) ∨ k = (386,979,22,0) ∨ k = (386,992,0,0) ∨ k = (386,992,1,0) ∨ k = (386,992,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0386.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P386L979S2O0.box = b := Option.some.inj (sourceP386L979S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0001.rowP386L979S2O0 p w inside
  · subst k
    have same : P386L979S3O0.box = b := Option.some.inj (sourceP386L979S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0001.rowP386L979S3O0 p w inside
  · subst k
    have same : P386L979S4O0.box = b := Option.some.inj (sourceP386L979S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0001.rowP386L979S4O0 p w inside
  · subst k
    have same : P386L979S5O0.box = b := Option.some.inj (sourceP386L979S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0001.rowP386L979S5O0 p w inside
  · subst k
    have same : P386L979S6O0.box = b := Option.some.inj (sourceP386L979S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0001.rowP386L979S6O0 p w inside
  · subst k
    have same : P386L979S11O0.box = b := Option.some.inj (sourceP386L979S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0001.rowP386L979S11O0 p w inside
  · subst k
    have same : P386L979S14O0.box = b := Option.some.inj (sourceP386L979S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0001.rowP386L979S14O0 p w inside
  · subst k
    have same : P386L979S15O0.box = b := Option.some.inj (sourceP386L979S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0001.rowP386L979S15O0 p w inside
  · subst k
    have same : P386L979S16O0.box = b := Option.some.inj (sourceP386L979S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0001.rowP386L979S16O0 p w inside
  · subst k
    have same : P386L979S17O0.box = b := Option.some.inj (sourceP386L979S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0001.rowP386L979S17O0 p w inside
  · subst k
    have same : P386L979S20O0.box = b := Option.some.inj (sourceP386L979S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0001.rowP386L979S20O0 p w inside
  · subst k
    have same : P386L979S21O0.box = b := Option.some.inj (sourceP386L979S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0001.rowP386L979S21O0 p w inside
  · subst k
    have same : P386L979S22O0.box = b := Option.some.inj (sourceP386L979S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0001.rowP386L979S22O0 p w inside
  · subst k
    have same : P386L992S0O0.box = b := Option.some.inj (sourceP386L992S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0001.rowP386L992S0O0 p w inside
  · subst k
    have same : P386L992S1O0.box = b := Option.some.inj (sourceP386L992S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0001.rowP386L992S1O0 p w inside
  · subst k
    have same : P386L992S2O0.box = b := Option.some.inj (sourceP386L992S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0001.rowP386L992S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0386Block0001
