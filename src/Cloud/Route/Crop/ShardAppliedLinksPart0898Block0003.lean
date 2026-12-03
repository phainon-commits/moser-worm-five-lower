import Cloud.Route.Crop.AppliedLinksPart0898Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((898,1140,2,0),P898L1140S2O0.box),((898,1140,4,0),P898L1140S4O0.box),((898,1140,6,0),P898L1140S6O0.box),((898,1140,8,0),P898L1140S8O0.box),((898,1181,0,0),P898L1181S0O0.box),((898,1212,0,0),P898L1212S0O0.box),((898,1212,1,0),P898L1212S1O0.box),((898,1212,2,0),P898L1212S2O0.box),((898,1212,3,0),P898L1212S3O0.box),((898,1212,4,0),P898L1212S4O0.box),((898,1212,5,0),P898L1212S5O0.box),((898,1212,6,0),P898L1212S6O0.box),((898,1216,5,0),P898L1216S5O0.box),((898,1216,6,0),P898L1216S6O0.box),((898,1216,11,0),P898L1216S11O0.box),((898,1216,15,0),P898L1216S15O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP898L1140S2O0 : source (898,1140,2,0) = some P898L1140S2O0.box := by decide +kernel
theorem sourceP898L1140S4O0 : source (898,1140,4,0) = some P898L1140S4O0.box := by decide +kernel
theorem sourceP898L1140S6O0 : source (898,1140,6,0) = some P898L1140S6O0.box := by decide +kernel
theorem sourceP898L1140S8O0 : source (898,1140,8,0) = some P898L1140S8O0.box := by decide +kernel
theorem sourceP898L1181S0O0 : source (898,1181,0,0) = some P898L1181S0O0.box := by decide +kernel
theorem sourceP898L1212S0O0 : source (898,1212,0,0) = some P898L1212S0O0.box := by decide +kernel
theorem sourceP898L1212S1O0 : source (898,1212,1,0) = some P898L1212S1O0.box := by decide +kernel
theorem sourceP898L1212S2O0 : source (898,1212,2,0) = some P898L1212S2O0.box := by decide +kernel
theorem sourceP898L1212S3O0 : source (898,1212,3,0) = some P898L1212S3O0.box := by decide +kernel
theorem sourceP898L1212S4O0 : source (898,1212,4,0) = some P898L1212S4O0.box := by decide +kernel
theorem sourceP898L1212S5O0 : source (898,1212,5,0) = some P898L1212S5O0.box := by decide +kernel
theorem sourceP898L1212S6O0 : source (898,1212,6,0) = some P898L1212S6O0.box := by decide +kernel
theorem sourceP898L1216S5O0 : source (898,1216,5,0) = some P898L1216S5O0.box := by decide +kernel
theorem sourceP898L1216S6O0 : source (898,1216,6,0) = some P898L1216S6O0.box := by decide +kernel
theorem sourceP898L1216S11O0 : source (898,1216,11,0) = some P898L1216S11O0.box := by decide +kernel
theorem sourceP898L1216S15O0 : source (898,1216,15,0) = some P898L1216S15O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (898,1140,2,0) ∨ k = (898,1140,4,0) ∨ k = (898,1140,6,0) ∨ k = (898,1140,8,0) ∨ k = (898,1181,0,0) ∨ k = (898,1212,0,0) ∨ k = (898,1212,1,0) ∨ k = (898,1212,2,0) ∨ k = (898,1212,3,0) ∨ k = (898,1212,4,0) ∨ k = (898,1212,5,0) ∨ k = (898,1212,6,0) ∨ k = (898,1216,5,0) ∨ k = (898,1216,6,0) ∨ k = (898,1216,11,0) ∨ k = (898,1216,15,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0898.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P898L1140S2O0.box = b := Option.some.inj (sourceP898L1140S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0003.rowP898L1140S2O0 p w inside
  · subst k
    have same : P898L1140S4O0.box = b := Option.some.inj (sourceP898L1140S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0003.rowP898L1140S4O0 p w inside
  · subst k
    have same : P898L1140S6O0.box = b := Option.some.inj (sourceP898L1140S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0003.rowP898L1140S6O0 p w inside
  · subst k
    have same : P898L1140S8O0.box = b := Option.some.inj (sourceP898L1140S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0003.rowP898L1140S8O0 p w inside
  · subst k
    have same : P898L1181S0O0.box = b := Option.some.inj (sourceP898L1181S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0003.rowP898L1181S0O0 p w inside
  · subst k
    have same : P898L1212S0O0.box = b := Option.some.inj (sourceP898L1212S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0003.rowP898L1212S0O0 p w inside
  · subst k
    have same : P898L1212S1O0.box = b := Option.some.inj (sourceP898L1212S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0003.rowP898L1212S1O0 p w inside
  · subst k
    have same : P898L1212S2O0.box = b := Option.some.inj (sourceP898L1212S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0003.rowP898L1212S2O0 p w inside
  · subst k
    have same : P898L1212S3O0.box = b := Option.some.inj (sourceP898L1212S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0003.rowP898L1212S3O0 p w inside
  · subst k
    have same : P898L1212S4O0.box = b := Option.some.inj (sourceP898L1212S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0003.rowP898L1212S4O0 p w inside
  · subst k
    have same : P898L1212S5O0.box = b := Option.some.inj (sourceP898L1212S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0003.rowP898L1212S5O0 p w inside
  · subst k
    have same : P898L1212S6O0.box = b := Option.some.inj (sourceP898L1212S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0003.rowP898L1212S6O0 p w inside
  · subst k
    have same : P898L1216S5O0.box = b := Option.some.inj (sourceP898L1216S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0003.rowP898L1216S5O0 p w inside
  · subst k
    have same : P898L1216S6O0.box = b := Option.some.inj (sourceP898L1216S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0003.rowP898L1216S6O0 p w inside
  · subst k
    have same : P898L1216S11O0.box = b := Option.some.inj (sourceP898L1216S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0003.rowP898L1216S11O0 p w inside
  · subst k
    have same : P898L1216S15O0.box = b := Option.some.inj (sourceP898L1216S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0003.rowP898L1216S15O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0003
