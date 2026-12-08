import Cloud.Route.Crop.AppliedLinksPart0898Block0012
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((898,2459,0,0),P898L2459S0O0.box),((898,2459,1,0),P898L2459S1O0.box),((898,2490,0,0),P898L2490S0O0.box),((898,2632,1,0),P898L2632S1O0.box),((898,2632,2,0),P898L2632S2O0.box),((898,2632,3,0),P898L2632S3O0.box),((898,2632,4,0),P898L2632S4O0.box),((898,2632,5,0),P898L2632S5O0.box),((898,2632,6,0),P898L2632S6O0.box),((898,2632,8,0),P898L2632S8O0.box),((898,2632,10,0),P898L2632S10O0.box),((898,2632,14,0),P898L2632S14O0.box),((898,2632,15,0),P898L2632S15O0.box),((898,2696,2,0),P898L2696S2O0.box),((898,2696,4,0),P898L2696S4O0.box),((898,2703,0,0),P898L2703S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP898L2459S0O0 : source (898,2459,0,0) = some P898L2459S0O0.box := by decide +kernel
theorem sourceP898L2459S1O0 : source (898,2459,1,0) = some P898L2459S1O0.box := by decide +kernel
theorem sourceP898L2490S0O0 : source (898,2490,0,0) = some P898L2490S0O0.box := by decide +kernel
theorem sourceP898L2632S1O0 : source (898,2632,1,0) = some P898L2632S1O0.box := by decide +kernel
theorem sourceP898L2632S2O0 : source (898,2632,2,0) = some P898L2632S2O0.box := by decide +kernel
theorem sourceP898L2632S3O0 : source (898,2632,3,0) = some P898L2632S3O0.box := by decide +kernel
theorem sourceP898L2632S4O0 : source (898,2632,4,0) = some P898L2632S4O0.box := by decide +kernel
theorem sourceP898L2632S5O0 : source (898,2632,5,0) = some P898L2632S5O0.box := by decide +kernel
theorem sourceP898L2632S6O0 : source (898,2632,6,0) = some P898L2632S6O0.box := by decide +kernel
theorem sourceP898L2632S8O0 : source (898,2632,8,0) = some P898L2632S8O0.box := by decide +kernel
theorem sourceP898L2632S10O0 : source (898,2632,10,0) = some P898L2632S10O0.box := by decide +kernel
theorem sourceP898L2632S14O0 : source (898,2632,14,0) = some P898L2632S14O0.box := by decide +kernel
theorem sourceP898L2632S15O0 : source (898,2632,15,0) = some P898L2632S15O0.box := by decide +kernel
theorem sourceP898L2696S2O0 : source (898,2696,2,0) = some P898L2696S2O0.box := by decide +kernel
theorem sourceP898L2696S4O0 : source (898,2696,4,0) = some P898L2696S4O0.box := by decide +kernel
theorem sourceP898L2703S0O0 : source (898,2703,0,0) = some P898L2703S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (898,2459,0,0) ∨ k = (898,2459,1,0) ∨ k = (898,2490,0,0) ∨ k = (898,2632,1,0) ∨ k = (898,2632,2,0) ∨ k = (898,2632,3,0) ∨ k = (898,2632,4,0) ∨ k = (898,2632,5,0) ∨ k = (898,2632,6,0) ∨ k = (898,2632,8,0) ∨ k = (898,2632,10,0) ∨ k = (898,2632,14,0) ∨ k = (898,2632,15,0) ∨ k = (898,2696,2,0) ∨ k = (898,2696,4,0) ∨ k = (898,2703,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0898.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P898L2459S0O0.box = b := Option.some.inj (sourceP898L2459S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0012.rowP898L2459S0O0 p w inside
  · subst k
    have same : P898L2459S1O0.box = b := Option.some.inj (sourceP898L2459S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0012.rowP898L2459S1O0 p w inside
  · subst k
    have same : P898L2490S0O0.box = b := Option.some.inj (sourceP898L2490S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0012.rowP898L2490S0O0 p w inside
  · subst k
    have same : P898L2632S1O0.box = b := Option.some.inj (sourceP898L2632S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0012.rowP898L2632S1O0 p w inside
  · subst k
    have same : P898L2632S2O0.box = b := Option.some.inj (sourceP898L2632S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0012.rowP898L2632S2O0 p w inside
  · subst k
    have same : P898L2632S3O0.box = b := Option.some.inj (sourceP898L2632S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0012.rowP898L2632S3O0 p w inside
  · subst k
    have same : P898L2632S4O0.box = b := Option.some.inj (sourceP898L2632S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0012.rowP898L2632S4O0 p w inside
  · subst k
    have same : P898L2632S5O0.box = b := Option.some.inj (sourceP898L2632S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0012.rowP898L2632S5O0 p w inside
  · subst k
    have same : P898L2632S6O0.box = b := Option.some.inj (sourceP898L2632S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0012.rowP898L2632S6O0 p w inside
  · subst k
    have same : P898L2632S8O0.box = b := Option.some.inj (sourceP898L2632S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0012.rowP898L2632S8O0 p w inside
  · subst k
    have same : P898L2632S10O0.box = b := Option.some.inj (sourceP898L2632S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0012.rowP898L2632S10O0 p w inside
  · subst k
    have same : P898L2632S14O0.box = b := Option.some.inj (sourceP898L2632S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0012.rowP898L2632S14O0 p w inside
  · subst k
    have same : P898L2632S15O0.box = b := Option.some.inj (sourceP898L2632S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0012.rowP898L2632S15O0 p w inside
  · subst k
    have same : P898L2696S2O0.box = b := Option.some.inj (sourceP898L2696S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0012.rowP898L2696S2O0 p w inside
  · subst k
    have same : P898L2696S4O0.box = b := Option.some.inj (sourceP898L2696S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0012.rowP898L2696S4O0 p w inside
  · subst k
    have same : P898L2703S0O0.box = b := Option.some.inj (sourceP898L2703S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0012.rowP898L2703S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0012
