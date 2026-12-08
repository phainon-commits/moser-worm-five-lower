import Cloud.Route.Crop.AppliedLinksPart0768Block0108
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0108
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27502,15,0),P768L27502S15O0.box),((768,27502,16,0),P768L27502S16O0.box),((768,27502,17,0),P768L27502S17O0.box),((768,27502,19,0),P768L27502S19O0.box),((768,27502,20,0),P768L27502S20O0.box),((768,27502,21,0),P768L27502S21O0.box),((768,27502,24,0),P768L27502S24O0.box),((768,27502,25,0),P768L27502S25O0.box),((768,27502,26,0),P768L27502S26O0.box),((768,27503,0,0),P768L27503S0O0.box),((768,27503,1,0),P768L27503S1O0.box),((768,27503,2,0),P768L27503S2O0.box),((768,27503,3,0),P768L27503S3O0.box),((768,27503,4,0),P768L27503S4O0.box),((768,27503,5,0),P768L27503S5O0.box),((768,27503,6,0),P768L27503S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27502S15O0 : source (768,27502,15,0) = some P768L27502S15O0.box := by decide +kernel
theorem sourceP768L27502S16O0 : source (768,27502,16,0) = some P768L27502S16O0.box := by decide +kernel
theorem sourceP768L27502S17O0 : source (768,27502,17,0) = some P768L27502S17O0.box := by decide +kernel
theorem sourceP768L27502S19O0 : source (768,27502,19,0) = some P768L27502S19O0.box := by decide +kernel
theorem sourceP768L27502S20O0 : source (768,27502,20,0) = some P768L27502S20O0.box := by decide +kernel
theorem sourceP768L27502S21O0 : source (768,27502,21,0) = some P768L27502S21O0.box := by decide +kernel
theorem sourceP768L27502S24O0 : source (768,27502,24,0) = some P768L27502S24O0.box := by decide +kernel
theorem sourceP768L27502S25O0 : source (768,27502,25,0) = some P768L27502S25O0.box := by decide +kernel
theorem sourceP768L27502S26O0 : source (768,27502,26,0) = some P768L27502S26O0.box := by decide +kernel
theorem sourceP768L27503S0O0 : source (768,27503,0,0) = some P768L27503S0O0.box := by decide +kernel
theorem sourceP768L27503S1O0 : source (768,27503,1,0) = some P768L27503S1O0.box := by decide +kernel
theorem sourceP768L27503S2O0 : source (768,27503,2,0) = some P768L27503S2O0.box := by decide +kernel
theorem sourceP768L27503S3O0 : source (768,27503,3,0) = some P768L27503S3O0.box := by decide +kernel
theorem sourceP768L27503S4O0 : source (768,27503,4,0) = some P768L27503S4O0.box := by decide +kernel
theorem sourceP768L27503S5O0 : source (768,27503,5,0) = some P768L27503S5O0.box := by decide +kernel
theorem sourceP768L27503S6O0 : source (768,27503,6,0) = some P768L27503S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27502,15,0) ∨ k = (768,27502,16,0) ∨ k = (768,27502,17,0) ∨ k = (768,27502,19,0) ∨ k = (768,27502,20,0) ∨ k = (768,27502,21,0) ∨ k = (768,27502,24,0) ∨ k = (768,27502,25,0) ∨ k = (768,27502,26,0) ∨ k = (768,27503,0,0) ∨ k = (768,27503,1,0) ∨ k = (768,27503,2,0) ∨ k = (768,27503,3,0) ∨ k = (768,27503,4,0) ∨ k = (768,27503,5,0) ∨ k = (768,27503,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27502S15O0.box = b := Option.some.inj (sourceP768L27502S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0108.rowP768L27502S15O0 p w inside
  · subst k
    have same : P768L27502S16O0.box = b := Option.some.inj (sourceP768L27502S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0108.rowP768L27502S16O0 p w inside
  · subst k
    have same : P768L27502S17O0.box = b := Option.some.inj (sourceP768L27502S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0108.rowP768L27502S17O0 p w inside
  · subst k
    have same : P768L27502S19O0.box = b := Option.some.inj (sourceP768L27502S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0108.rowP768L27502S19O0 p w inside
  · subst k
    have same : P768L27502S20O0.box = b := Option.some.inj (sourceP768L27502S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0108.rowP768L27502S20O0 p w inside
  · subst k
    have same : P768L27502S21O0.box = b := Option.some.inj (sourceP768L27502S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0108.rowP768L27502S21O0 p w inside
  · subst k
    have same : P768L27502S24O0.box = b := Option.some.inj (sourceP768L27502S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0108.rowP768L27502S24O0 p w inside
  · subst k
    have same : P768L27502S25O0.box = b := Option.some.inj (sourceP768L27502S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0108.rowP768L27502S25O0 p w inside
  · subst k
    have same : P768L27502S26O0.box = b := Option.some.inj (sourceP768L27502S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0108.rowP768L27502S26O0 p w inside
  · subst k
    have same : P768L27503S0O0.box = b := Option.some.inj (sourceP768L27503S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0108.rowP768L27503S0O0 p w inside
  · subst k
    have same : P768L27503S1O0.box = b := Option.some.inj (sourceP768L27503S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0108.rowP768L27503S1O0 p w inside
  · subst k
    have same : P768L27503S2O0.box = b := Option.some.inj (sourceP768L27503S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0108.rowP768L27503S2O0 p w inside
  · subst k
    have same : P768L27503S3O0.box = b := Option.some.inj (sourceP768L27503S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0108.rowP768L27503S3O0 p w inside
  · subst k
    have same : P768L27503S4O0.box = b := Option.some.inj (sourceP768L27503S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0108.rowP768L27503S4O0 p w inside
  · subst k
    have same : P768L27503S5O0.box = b := Option.some.inj (sourceP768L27503S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0108.rowP768L27503S5O0 p w inside
  · subst k
    have same : P768L27503S6O0.box = b := Option.some.inj (sourceP768L27503S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0108.rowP768L27503S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0108
