import Cloud.Route.Crop.AppliedLinksPart0784Block0019
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0019
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,11923,22,0),P784L11923S22O0.box),((784,11988,26,0),P784L11988S26O0.box),((784,12109,7,0),P784L12109S7O0.box),((784,12125,2,0),P784L12125S2O0.box),((784,12725,0,0),P784L12725S0O0.box),((784,12725,1,0),P784L12725S1O0.box),((784,12725,2,0),P784L12725S2O0.box),((784,12725,3,0),P784L12725S3O0.box),((784,12725,6,0),P784L12725S6O0.box),((784,12725,7,0),P784L12725S7O0.box),((784,12725,8,0),P784L12725S8O0.box),((784,12725,9,0),P784L12725S9O0.box),((784,12729,0,0),P784L12729S0O0.box),((784,12729,1,0),P784L12729S1O0.box),((784,12729,2,0),P784L12729S2O0.box),((784,12729,3,0),P784L12729S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L11923S22O0 : source (784,11923,22,0) = some P784L11923S22O0.box := by decide +kernel
theorem sourceP784L11988S26O0 : source (784,11988,26,0) = some P784L11988S26O0.box := by decide +kernel
theorem sourceP784L12109S7O0 : source (784,12109,7,0) = some P784L12109S7O0.box := by decide +kernel
theorem sourceP784L12125S2O0 : source (784,12125,2,0) = some P784L12125S2O0.box := by decide +kernel
theorem sourceP784L12725S0O0 : source (784,12725,0,0) = some P784L12725S0O0.box := by decide +kernel
theorem sourceP784L12725S1O0 : source (784,12725,1,0) = some P784L12725S1O0.box := by decide +kernel
theorem sourceP784L12725S2O0 : source (784,12725,2,0) = some P784L12725S2O0.box := by decide +kernel
theorem sourceP784L12725S3O0 : source (784,12725,3,0) = some P784L12725S3O0.box := by decide +kernel
theorem sourceP784L12725S6O0 : source (784,12725,6,0) = some P784L12725S6O0.box := by decide +kernel
theorem sourceP784L12725S7O0 : source (784,12725,7,0) = some P784L12725S7O0.box := by decide +kernel
theorem sourceP784L12725S8O0 : source (784,12725,8,0) = some P784L12725S8O0.box := by decide +kernel
theorem sourceP784L12725S9O0 : source (784,12725,9,0) = some P784L12725S9O0.box := by decide +kernel
theorem sourceP784L12729S0O0 : source (784,12729,0,0) = some P784L12729S0O0.box := by decide +kernel
theorem sourceP784L12729S1O0 : source (784,12729,1,0) = some P784L12729S1O0.box := by decide +kernel
theorem sourceP784L12729S2O0 : source (784,12729,2,0) = some P784L12729S2O0.box := by decide +kernel
theorem sourceP784L12729S3O0 : source (784,12729,3,0) = some P784L12729S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,11923,22,0) ∨ k = (784,11988,26,0) ∨ k = (784,12109,7,0) ∨ k = (784,12125,2,0) ∨ k = (784,12725,0,0) ∨ k = (784,12725,1,0) ∨ k = (784,12725,2,0) ∨ k = (784,12725,3,0) ∨ k = (784,12725,6,0) ∨ k = (784,12725,7,0) ∨ k = (784,12725,8,0) ∨ k = (784,12725,9,0) ∨ k = (784,12729,0,0) ∨ k = (784,12729,1,0) ∨ k = (784,12729,2,0) ∨ k = (784,12729,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P784L11923S22O0.box = b := Option.some.inj (sourceP784L11923S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0019.rowP784L11923S22O0 p w inside
  · subst k
    have same : P784L11988S26O0.box = b := Option.some.inj (sourceP784L11988S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0019.rowP784L11988S26O0 p w inside
  · subst k
    have same : P784L12109S7O0.box = b := Option.some.inj (sourceP784L12109S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0019.rowP784L12109S7O0 p w inside
  · subst k
    have same : P784L12125S2O0.box = b := Option.some.inj (sourceP784L12125S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0019.rowP784L12125S2O0 p w inside
  · subst k
    have same : P784L12725S0O0.box = b := Option.some.inj (sourceP784L12725S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0019.rowP784L12725S0O0 p w inside
  · subst k
    have same : P784L12725S1O0.box = b := Option.some.inj (sourceP784L12725S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0019.rowP784L12725S1O0 p w inside
  · subst k
    have same : P784L12725S2O0.box = b := Option.some.inj (sourceP784L12725S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0019.rowP784L12725S2O0 p w inside
  · subst k
    have same : P784L12725S3O0.box = b := Option.some.inj (sourceP784L12725S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0019.rowP784L12725S3O0 p w inside
  · subst k
    have same : P784L12725S6O0.box = b := Option.some.inj (sourceP784L12725S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0019.rowP784L12725S6O0 p w inside
  · subst k
    have same : P784L12725S7O0.box = b := Option.some.inj (sourceP784L12725S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0019.rowP784L12725S7O0 p w inside
  · subst k
    have same : P784L12725S8O0.box = b := Option.some.inj (sourceP784L12725S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0019.rowP784L12725S8O0 p w inside
  · subst k
    have same : P784L12725S9O0.box = b := Option.some.inj (sourceP784L12725S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0019.rowP784L12725S9O0 p w inside
  · subst k
    have same : P784L12729S0O0.box = b := Option.some.inj (sourceP784L12729S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0019.rowP784L12729S0O0 p w inside
  · subst k
    have same : P784L12729S1O0.box = b := Option.some.inj (sourceP784L12729S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0019.rowP784L12729S1O0 p w inside
  · subst k
    have same : P784L12729S2O0.box = b := Option.some.inj (sourceP784L12729S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0019.rowP784L12729S2O0 p w inside
  · subst k
    have same : P784L12729S3O0.box = b := Option.some.inj (sourceP784L12729S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0019.rowP784L12729S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0019
