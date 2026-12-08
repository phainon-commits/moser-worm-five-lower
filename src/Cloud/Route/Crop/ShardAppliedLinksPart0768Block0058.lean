import Cloud.Route.Crop.AppliedLinksPart0768Block0058
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0058
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,26181,15,0),P768L26181S15O0.box),((768,26182,0,0),P768L26182S0O0.box),((768,26182,1,0),P768L26182S1O0.box),((768,26182,2,0),P768L26182S2O0.box),((768,26182,3,0),P768L26182S3O0.box),((768,26182,4,0),P768L26182S4O0.box),((768,26182,5,0),P768L26182S5O0.box),((768,26182,6,0),P768L26182S6O0.box),((768,26182,7,0),P768L26182S7O0.box),((768,26185,0,0),P768L26185S0O0.box),((768,26185,1,0),P768L26185S1O0.box),((768,26185,3,0),P768L26185S3O0.box),((768,26185,5,0),P768L26185S5O0.box),((768,26185,7,0),P768L26185S7O0.box),((768,26185,9,0),P768L26185S9O0.box),((768,26185,10,0),P768L26185S10O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L26181S15O0 : source (768,26181,15,0) = some P768L26181S15O0.box := by decide +kernel
theorem sourceP768L26182S0O0 : source (768,26182,0,0) = some P768L26182S0O0.box := by decide +kernel
theorem sourceP768L26182S1O0 : source (768,26182,1,0) = some P768L26182S1O0.box := by decide +kernel
theorem sourceP768L26182S2O0 : source (768,26182,2,0) = some P768L26182S2O0.box := by decide +kernel
theorem sourceP768L26182S3O0 : source (768,26182,3,0) = some P768L26182S3O0.box := by decide +kernel
theorem sourceP768L26182S4O0 : source (768,26182,4,0) = some P768L26182S4O0.box := by decide +kernel
theorem sourceP768L26182S5O0 : source (768,26182,5,0) = some P768L26182S5O0.box := by decide +kernel
theorem sourceP768L26182S6O0 : source (768,26182,6,0) = some P768L26182S6O0.box := by decide +kernel
theorem sourceP768L26182S7O0 : source (768,26182,7,0) = some P768L26182S7O0.box := by decide +kernel
theorem sourceP768L26185S0O0 : source (768,26185,0,0) = some P768L26185S0O0.box := by decide +kernel
theorem sourceP768L26185S1O0 : source (768,26185,1,0) = some P768L26185S1O0.box := by decide +kernel
theorem sourceP768L26185S3O0 : source (768,26185,3,0) = some P768L26185S3O0.box := by decide +kernel
theorem sourceP768L26185S5O0 : source (768,26185,5,0) = some P768L26185S5O0.box := by decide +kernel
theorem sourceP768L26185S7O0 : source (768,26185,7,0) = some P768L26185S7O0.box := by decide +kernel
theorem sourceP768L26185S9O0 : source (768,26185,9,0) = some P768L26185S9O0.box := by decide +kernel
theorem sourceP768L26185S10O0 : source (768,26185,10,0) = some P768L26185S10O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,26181,15,0) ∨ k = (768,26182,0,0) ∨ k = (768,26182,1,0) ∨ k = (768,26182,2,0) ∨ k = (768,26182,3,0) ∨ k = (768,26182,4,0) ∨ k = (768,26182,5,0) ∨ k = (768,26182,6,0) ∨ k = (768,26182,7,0) ∨ k = (768,26185,0,0) ∨ k = (768,26185,1,0) ∨ k = (768,26185,3,0) ∨ k = (768,26185,5,0) ∨ k = (768,26185,7,0) ∨ k = (768,26185,9,0) ∨ k = (768,26185,10,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L26181S15O0.box = b := Option.some.inj (sourceP768L26181S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0058.rowP768L26181S15O0 p w inside
  · subst k
    have same : P768L26182S0O0.box = b := Option.some.inj (sourceP768L26182S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0058.rowP768L26182S0O0 p w inside
  · subst k
    have same : P768L26182S1O0.box = b := Option.some.inj (sourceP768L26182S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0058.rowP768L26182S1O0 p w inside
  · subst k
    have same : P768L26182S2O0.box = b := Option.some.inj (sourceP768L26182S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0058.rowP768L26182S2O0 p w inside
  · subst k
    have same : P768L26182S3O0.box = b := Option.some.inj (sourceP768L26182S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0058.rowP768L26182S3O0 p w inside
  · subst k
    have same : P768L26182S4O0.box = b := Option.some.inj (sourceP768L26182S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0058.rowP768L26182S4O0 p w inside
  · subst k
    have same : P768L26182S5O0.box = b := Option.some.inj (sourceP768L26182S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0058.rowP768L26182S5O0 p w inside
  · subst k
    have same : P768L26182S6O0.box = b := Option.some.inj (sourceP768L26182S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0058.rowP768L26182S6O0 p w inside
  · subst k
    have same : P768L26182S7O0.box = b := Option.some.inj (sourceP768L26182S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0058.rowP768L26182S7O0 p w inside
  · subst k
    have same : P768L26185S0O0.box = b := Option.some.inj (sourceP768L26185S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0058.rowP768L26185S0O0 p w inside
  · subst k
    have same : P768L26185S1O0.box = b := Option.some.inj (sourceP768L26185S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0058.rowP768L26185S1O0 p w inside
  · subst k
    have same : P768L26185S3O0.box = b := Option.some.inj (sourceP768L26185S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0058.rowP768L26185S3O0 p w inside
  · subst k
    have same : P768L26185S5O0.box = b := Option.some.inj (sourceP768L26185S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0058.rowP768L26185S5O0 p w inside
  · subst k
    have same : P768L26185S7O0.box = b := Option.some.inj (sourceP768L26185S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0058.rowP768L26185S7O0 p w inside
  · subst k
    have same : P768L26185S9O0.box = b := Option.some.inj (sourceP768L26185S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0058.rowP768L26185S9O0 p w inside
  · subst k
    have same : P768L26185S10O0.box = b := Option.some.inj (sourceP768L26185S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0058.rowP768L26185S10O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0058
