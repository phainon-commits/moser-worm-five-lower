import Cloud.Route.Crop.AppliedLinksPart0768Block0257
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0257
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,34659,6,0),P768L34659S6O0.box),((768,34659,8,0),P768L34659S8O0.box),((768,34659,14,0),P768L34659S14O0.box),((768,34661,2,0),P768L34661S2O0.box),((768,34661,6,0),P768L34661S6O0.box),((768,34661,15,0),P768L34661S15O0.box),((768,34663,2,0),P768L34663S2O0.box),((768,34663,3,0),P768L34663S3O0.box),((768,34672,1,0),P768L34672S1O0.box),((768,34672,5,0),P768L34672S5O0.box),((768,34672,10,0),P768L34672S10O0.box),((768,34673,0,0),P768L34673S0O0.box),((768,34680,17,0),P768L34680S17O0.box),((768,34680,18,0),P768L34680S18O0.box),((768,34682,0,0),P768L34682S0O0.box),((768,34682,1,0),P768L34682S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L34659S6O0 : source (768,34659,6,0) = some P768L34659S6O0.box := by decide +kernel
theorem sourceP768L34659S8O0 : source (768,34659,8,0) = some P768L34659S8O0.box := by decide +kernel
theorem sourceP768L34659S14O0 : source (768,34659,14,0) = some P768L34659S14O0.box := by decide +kernel
theorem sourceP768L34661S2O0 : source (768,34661,2,0) = some P768L34661S2O0.box := by decide +kernel
theorem sourceP768L34661S6O0 : source (768,34661,6,0) = some P768L34661S6O0.box := by decide +kernel
theorem sourceP768L34661S15O0 : source (768,34661,15,0) = some P768L34661S15O0.box := by decide +kernel
theorem sourceP768L34663S2O0 : source (768,34663,2,0) = some P768L34663S2O0.box := by decide +kernel
theorem sourceP768L34663S3O0 : source (768,34663,3,0) = some P768L34663S3O0.box := by decide +kernel
theorem sourceP768L34672S1O0 : source (768,34672,1,0) = some P768L34672S1O0.box := by decide +kernel
theorem sourceP768L34672S5O0 : source (768,34672,5,0) = some P768L34672S5O0.box := by decide +kernel
theorem sourceP768L34672S10O0 : source (768,34672,10,0) = some P768L34672S10O0.box := by decide +kernel
theorem sourceP768L34673S0O0 : source (768,34673,0,0) = some P768L34673S0O0.box := by decide +kernel
theorem sourceP768L34680S17O0 : source (768,34680,17,0) = some P768L34680S17O0.box := by decide +kernel
theorem sourceP768L34680S18O0 : source (768,34680,18,0) = some P768L34680S18O0.box := by decide +kernel
theorem sourceP768L34682S0O0 : source (768,34682,0,0) = some P768L34682S0O0.box := by decide +kernel
theorem sourceP768L34682S1O0 : source (768,34682,1,0) = some P768L34682S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,34659,6,0) ∨ k = (768,34659,8,0) ∨ k = (768,34659,14,0) ∨ k = (768,34661,2,0) ∨ k = (768,34661,6,0) ∨ k = (768,34661,15,0) ∨ k = (768,34663,2,0) ∨ k = (768,34663,3,0) ∨ k = (768,34672,1,0) ∨ k = (768,34672,5,0) ∨ k = (768,34672,10,0) ∨ k = (768,34673,0,0) ∨ k = (768,34680,17,0) ∨ k = (768,34680,18,0) ∨ k = (768,34682,0,0) ∨ k = (768,34682,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L34659S6O0.box = b := Option.some.inj (sourceP768L34659S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0257.rowP768L34659S6O0 p w inside
  · subst k
    have same : P768L34659S8O0.box = b := Option.some.inj (sourceP768L34659S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0257.rowP768L34659S8O0 p w inside
  · subst k
    have same : P768L34659S14O0.box = b := Option.some.inj (sourceP768L34659S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0257.rowP768L34659S14O0 p w inside
  · subst k
    have same : P768L34661S2O0.box = b := Option.some.inj (sourceP768L34661S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0257.rowP768L34661S2O0 p w inside
  · subst k
    have same : P768L34661S6O0.box = b := Option.some.inj (sourceP768L34661S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0257.rowP768L34661S6O0 p w inside
  · subst k
    have same : P768L34661S15O0.box = b := Option.some.inj (sourceP768L34661S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0257.rowP768L34661S15O0 p w inside
  · subst k
    have same : P768L34663S2O0.box = b := Option.some.inj (sourceP768L34663S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0257.rowP768L34663S2O0 p w inside
  · subst k
    have same : P768L34663S3O0.box = b := Option.some.inj (sourceP768L34663S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0257.rowP768L34663S3O0 p w inside
  · subst k
    have same : P768L34672S1O0.box = b := Option.some.inj (sourceP768L34672S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0257.rowP768L34672S1O0 p w inside
  · subst k
    have same : P768L34672S5O0.box = b := Option.some.inj (sourceP768L34672S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0257.rowP768L34672S5O0 p w inside
  · subst k
    have same : P768L34672S10O0.box = b := Option.some.inj (sourceP768L34672S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0257.rowP768L34672S10O0 p w inside
  · subst k
    have same : P768L34673S0O0.box = b := Option.some.inj (sourceP768L34673S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0257.rowP768L34673S0O0 p w inside
  · subst k
    have same : P768L34680S17O0.box = b := Option.some.inj (sourceP768L34680S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0257.rowP768L34680S17O0 p w inside
  · subst k
    have same : P768L34680S18O0.box = b := Option.some.inj (sourceP768L34680S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0257.rowP768L34680S18O0 p w inside
  · subst k
    have same : P768L34682S0O0.box = b := Option.some.inj (sourceP768L34682S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0257.rowP768L34682S0O0 p w inside
  · subst k
    have same : P768L34682S1O0.box = b := Option.some.inj (sourceP768L34682S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0257.rowP768L34682S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0257
