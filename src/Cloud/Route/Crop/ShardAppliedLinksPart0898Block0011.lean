import Cloud.Route.Crop.AppliedLinksPart0898Block0011
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((898,2261,16,0),P898L2261S16O0.box),((898,2261,17,0),P898L2261S17O0.box),((898,2261,18,0),P898L2261S18O0.box),((898,2261,19,0),P898L2261S19O0.box),((898,2447,0,0),P898L2447S0O0.box),((898,2447,1,0),P898L2447S1O0.box),((898,2447,2,0),P898L2447S2O0.box),((898,2447,3,0),P898L2447S3O0.box),((898,2447,4,0),P898L2447S4O0.box),((898,2447,5,0),P898L2447S5O0.box),((898,2447,9,0),P898L2447S9O0.box),((898,2447,12,0),P898L2447S12O0.box),((898,2453,0,0),P898L2453S0O0.box),((898,2453,1,0),P898L2453S1O0.box),((898,2453,2,0),P898L2453S2O0.box),((898,2453,3,0),P898L2453S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP898L2261S16O0 : source (898,2261,16,0) = some P898L2261S16O0.box := by decide +kernel
theorem sourceP898L2261S17O0 : source (898,2261,17,0) = some P898L2261S17O0.box := by decide +kernel
theorem sourceP898L2261S18O0 : source (898,2261,18,0) = some P898L2261S18O0.box := by decide +kernel
theorem sourceP898L2261S19O0 : source (898,2261,19,0) = some P898L2261S19O0.box := by decide +kernel
theorem sourceP898L2447S0O0 : source (898,2447,0,0) = some P898L2447S0O0.box := by decide +kernel
theorem sourceP898L2447S1O0 : source (898,2447,1,0) = some P898L2447S1O0.box := by decide +kernel
theorem sourceP898L2447S2O0 : source (898,2447,2,0) = some P898L2447S2O0.box := by decide +kernel
theorem sourceP898L2447S3O0 : source (898,2447,3,0) = some P898L2447S3O0.box := by decide +kernel
theorem sourceP898L2447S4O0 : source (898,2447,4,0) = some P898L2447S4O0.box := by decide +kernel
theorem sourceP898L2447S5O0 : source (898,2447,5,0) = some P898L2447S5O0.box := by decide +kernel
theorem sourceP898L2447S9O0 : source (898,2447,9,0) = some P898L2447S9O0.box := by decide +kernel
theorem sourceP898L2447S12O0 : source (898,2447,12,0) = some P898L2447S12O0.box := by decide +kernel
theorem sourceP898L2453S0O0 : source (898,2453,0,0) = some P898L2453S0O0.box := by decide +kernel
theorem sourceP898L2453S1O0 : source (898,2453,1,0) = some P898L2453S1O0.box := by decide +kernel
theorem sourceP898L2453S2O0 : source (898,2453,2,0) = some P898L2453S2O0.box := by decide +kernel
theorem sourceP898L2453S3O0 : source (898,2453,3,0) = some P898L2453S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (898,2261,16,0) ∨ k = (898,2261,17,0) ∨ k = (898,2261,18,0) ∨ k = (898,2261,19,0) ∨ k = (898,2447,0,0) ∨ k = (898,2447,1,0) ∨ k = (898,2447,2,0) ∨ k = (898,2447,3,0) ∨ k = (898,2447,4,0) ∨ k = (898,2447,5,0) ∨ k = (898,2447,9,0) ∨ k = (898,2447,12,0) ∨ k = (898,2453,0,0) ∨ k = (898,2453,1,0) ∨ k = (898,2453,2,0) ∨ k = (898,2453,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0898.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P898L2261S16O0.box = b := Option.some.inj (sourceP898L2261S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0011.rowP898L2261S16O0 p w inside
  · subst k
    have same : P898L2261S17O0.box = b := Option.some.inj (sourceP898L2261S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0011.rowP898L2261S17O0 p w inside
  · subst k
    have same : P898L2261S18O0.box = b := Option.some.inj (sourceP898L2261S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0011.rowP898L2261S18O0 p w inside
  · subst k
    have same : P898L2261S19O0.box = b := Option.some.inj (sourceP898L2261S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0011.rowP898L2261S19O0 p w inside
  · subst k
    have same : P898L2447S0O0.box = b := Option.some.inj (sourceP898L2447S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0011.rowP898L2447S0O0 p w inside
  · subst k
    have same : P898L2447S1O0.box = b := Option.some.inj (sourceP898L2447S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0011.rowP898L2447S1O0 p w inside
  · subst k
    have same : P898L2447S2O0.box = b := Option.some.inj (sourceP898L2447S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0011.rowP898L2447S2O0 p w inside
  · subst k
    have same : P898L2447S3O0.box = b := Option.some.inj (sourceP898L2447S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0011.rowP898L2447S3O0 p w inside
  · subst k
    have same : P898L2447S4O0.box = b := Option.some.inj (sourceP898L2447S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0011.rowP898L2447S4O0 p w inside
  · subst k
    have same : P898L2447S5O0.box = b := Option.some.inj (sourceP898L2447S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0011.rowP898L2447S5O0 p w inside
  · subst k
    have same : P898L2447S9O0.box = b := Option.some.inj (sourceP898L2447S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0011.rowP898L2447S9O0 p w inside
  · subst k
    have same : P898L2447S12O0.box = b := Option.some.inj (sourceP898L2447S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0011.rowP898L2447S12O0 p w inside
  · subst k
    have same : P898L2453S0O0.box = b := Option.some.inj (sourceP898L2453S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0011.rowP898L2453S0O0 p w inside
  · subst k
    have same : P898L2453S1O0.box = b := Option.some.inj (sourceP898L2453S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0011.rowP898L2453S1O0 p w inside
  · subst k
    have same : P898L2453S2O0.box = b := Option.some.inj (sourceP898L2453S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0011.rowP898L2453S2O0 p w inside
  · subst k
    have same : P898L2453S3O0.box = b := Option.some.inj (sourceP898L2453S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0011.rowP898L2453S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0011
