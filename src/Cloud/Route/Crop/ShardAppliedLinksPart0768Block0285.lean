import Cloud.Route.Crop.AppliedLinksPart0768Block0285
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0285
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,35536,4,0),P768L35536S4O0.box),((768,35536,6,0),P768L35536S6O0.box),((768,35536,7,0),P768L35536S7O0.box),((768,35538,0,0),P768L35538S0O0.box),((768,35538,1,0),P768L35538S1O0.box),((768,35538,2,0),P768L35538S2O0.box),((768,35538,6,0),P768L35538S6O0.box),((768,35540,0,0),P768L35540S0O0.box),((768,35540,1,0),P768L35540S1O0.box),((768,35540,2,0),P768L35540S2O0.box),((768,35540,3,0),P768L35540S3O0.box),((768,35540,4,0),P768L35540S4O0.box),((768,35542,0,0),P768L35542S0O0.box),((768,35542,1,0),P768L35542S1O0.box),((768,35543,8,0),P768L35543S8O0.box),((768,35543,12,0),P768L35543S12O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L35536S4O0 : source (768,35536,4,0) = some P768L35536S4O0.box := by decide +kernel
theorem sourceP768L35536S6O0 : source (768,35536,6,0) = some P768L35536S6O0.box := by decide +kernel
theorem sourceP768L35536S7O0 : source (768,35536,7,0) = some P768L35536S7O0.box := by decide +kernel
theorem sourceP768L35538S0O0 : source (768,35538,0,0) = some P768L35538S0O0.box := by decide +kernel
theorem sourceP768L35538S1O0 : source (768,35538,1,0) = some P768L35538S1O0.box := by decide +kernel
theorem sourceP768L35538S2O0 : source (768,35538,2,0) = some P768L35538S2O0.box := by decide +kernel
theorem sourceP768L35538S6O0 : source (768,35538,6,0) = some P768L35538S6O0.box := by decide +kernel
theorem sourceP768L35540S0O0 : source (768,35540,0,0) = some P768L35540S0O0.box := by decide +kernel
theorem sourceP768L35540S1O0 : source (768,35540,1,0) = some P768L35540S1O0.box := by decide +kernel
theorem sourceP768L35540S2O0 : source (768,35540,2,0) = some P768L35540S2O0.box := by decide +kernel
theorem sourceP768L35540S3O0 : source (768,35540,3,0) = some P768L35540S3O0.box := by decide +kernel
theorem sourceP768L35540S4O0 : source (768,35540,4,0) = some P768L35540S4O0.box := by decide +kernel
theorem sourceP768L35542S0O0 : source (768,35542,0,0) = some P768L35542S0O0.box := by decide +kernel
theorem sourceP768L35542S1O0 : source (768,35542,1,0) = some P768L35542S1O0.box := by decide +kernel
theorem sourceP768L35543S8O0 : source (768,35543,8,0) = some P768L35543S8O0.box := by decide +kernel
theorem sourceP768L35543S12O0 : source (768,35543,12,0) = some P768L35543S12O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,35536,4,0) ∨ k = (768,35536,6,0) ∨ k = (768,35536,7,0) ∨ k = (768,35538,0,0) ∨ k = (768,35538,1,0) ∨ k = (768,35538,2,0) ∨ k = (768,35538,6,0) ∨ k = (768,35540,0,0) ∨ k = (768,35540,1,0) ∨ k = (768,35540,2,0) ∨ k = (768,35540,3,0) ∨ k = (768,35540,4,0) ∨ k = (768,35542,0,0) ∨ k = (768,35542,1,0) ∨ k = (768,35543,8,0) ∨ k = (768,35543,12,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L35536S4O0.box = b := Option.some.inj (sourceP768L35536S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0285.rowP768L35536S4O0 p w inside
  · subst k
    have same : P768L35536S6O0.box = b := Option.some.inj (sourceP768L35536S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0285.rowP768L35536S6O0 p w inside
  · subst k
    have same : P768L35536S7O0.box = b := Option.some.inj (sourceP768L35536S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0285.rowP768L35536S7O0 p w inside
  · subst k
    have same : P768L35538S0O0.box = b := Option.some.inj (sourceP768L35538S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0285.rowP768L35538S0O0 p w inside
  · subst k
    have same : P768L35538S1O0.box = b := Option.some.inj (sourceP768L35538S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0285.rowP768L35538S1O0 p w inside
  · subst k
    have same : P768L35538S2O0.box = b := Option.some.inj (sourceP768L35538S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0285.rowP768L35538S2O0 p w inside
  · subst k
    have same : P768L35538S6O0.box = b := Option.some.inj (sourceP768L35538S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0285.rowP768L35538S6O0 p w inside
  · subst k
    have same : P768L35540S0O0.box = b := Option.some.inj (sourceP768L35540S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0285.rowP768L35540S0O0 p w inside
  · subst k
    have same : P768L35540S1O0.box = b := Option.some.inj (sourceP768L35540S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0285.rowP768L35540S1O0 p w inside
  · subst k
    have same : P768L35540S2O0.box = b := Option.some.inj (sourceP768L35540S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0285.rowP768L35540S2O0 p w inside
  · subst k
    have same : P768L35540S3O0.box = b := Option.some.inj (sourceP768L35540S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0285.rowP768L35540S3O0 p w inside
  · subst k
    have same : P768L35540S4O0.box = b := Option.some.inj (sourceP768L35540S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0285.rowP768L35540S4O0 p w inside
  · subst k
    have same : P768L35542S0O0.box = b := Option.some.inj (sourceP768L35542S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0285.rowP768L35542S0O0 p w inside
  · subst k
    have same : P768L35542S1O0.box = b := Option.some.inj (sourceP768L35542S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0285.rowP768L35542S1O0 p w inside
  · subst k
    have same : P768L35543S8O0.box = b := Option.some.inj (sourceP768L35543S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0285.rowP768L35543S8O0 p w inside
  · subst k
    have same : P768L35543S12O0.box = b := Option.some.inj (sourceP768L35543S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0285.rowP768L35543S12O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0285
