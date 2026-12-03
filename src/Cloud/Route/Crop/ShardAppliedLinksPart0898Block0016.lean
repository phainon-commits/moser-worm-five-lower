import Cloud.Route.Crop.AppliedLinksPart0898Block0016
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0016
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((898,3312,13,0),P898L3312S13O0.box),((898,3312,14,0),P898L3312S14O0.box),((898,3334,0,0),P898L3334S0O0.box),((898,3334,1,0),P898L3334S1O0.box),((898,3334,2,0),P898L3334S2O0.box),((898,3334,3,0),P898L3334S3O0.box),((898,3334,4,0),P898L3334S4O0.box),((898,3334,5,0),P898L3334S5O0.box),((898,3334,6,0),P898L3334S6O0.box),((898,3334,7,0),P898L3334S7O0.box),((898,3334,8,0),P898L3334S8O0.box),((898,3334,10,0),P898L3334S10O0.box),((898,3334,11,0),P898L3334S11O0.box),((898,3334,12,0),P898L3334S12O0.box),((898,3334,13,0),P898L3334S13O0.box),((898,3344,0,0),P898L3344S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP898L3312S13O0 : source (898,3312,13,0) = some P898L3312S13O0.box := by decide +kernel
theorem sourceP898L3312S14O0 : source (898,3312,14,0) = some P898L3312S14O0.box := by decide +kernel
theorem sourceP898L3334S0O0 : source (898,3334,0,0) = some P898L3334S0O0.box := by decide +kernel
theorem sourceP898L3334S1O0 : source (898,3334,1,0) = some P898L3334S1O0.box := by decide +kernel
theorem sourceP898L3334S2O0 : source (898,3334,2,0) = some P898L3334S2O0.box := by decide +kernel
theorem sourceP898L3334S3O0 : source (898,3334,3,0) = some P898L3334S3O0.box := by decide +kernel
theorem sourceP898L3334S4O0 : source (898,3334,4,0) = some P898L3334S4O0.box := by decide +kernel
theorem sourceP898L3334S5O0 : source (898,3334,5,0) = some P898L3334S5O0.box := by decide +kernel
theorem sourceP898L3334S6O0 : source (898,3334,6,0) = some P898L3334S6O0.box := by decide +kernel
theorem sourceP898L3334S7O0 : source (898,3334,7,0) = some P898L3334S7O0.box := by decide +kernel
theorem sourceP898L3334S8O0 : source (898,3334,8,0) = some P898L3334S8O0.box := by decide +kernel
theorem sourceP898L3334S10O0 : source (898,3334,10,0) = some P898L3334S10O0.box := by decide +kernel
theorem sourceP898L3334S11O0 : source (898,3334,11,0) = some P898L3334S11O0.box := by decide +kernel
theorem sourceP898L3334S12O0 : source (898,3334,12,0) = some P898L3334S12O0.box := by decide +kernel
theorem sourceP898L3334S13O0 : source (898,3334,13,0) = some P898L3334S13O0.box := by decide +kernel
theorem sourceP898L3344S0O0 : source (898,3344,0,0) = some P898L3344S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (898,3312,13,0) ∨ k = (898,3312,14,0) ∨ k = (898,3334,0,0) ∨ k = (898,3334,1,0) ∨ k = (898,3334,2,0) ∨ k = (898,3334,3,0) ∨ k = (898,3334,4,0) ∨ k = (898,3334,5,0) ∨ k = (898,3334,6,0) ∨ k = (898,3334,7,0) ∨ k = (898,3334,8,0) ∨ k = (898,3334,10,0) ∨ k = (898,3334,11,0) ∨ k = (898,3334,12,0) ∨ k = (898,3334,13,0) ∨ k = (898,3344,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0898.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P898L3312S13O0.box = b := Option.some.inj (sourceP898L3312S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0016.rowP898L3312S13O0 p w inside
  · subst k
    have same : P898L3312S14O0.box = b := Option.some.inj (sourceP898L3312S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0016.rowP898L3312S14O0 p w inside
  · subst k
    have same : P898L3334S0O0.box = b := Option.some.inj (sourceP898L3334S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0016.rowP898L3334S0O0 p w inside
  · subst k
    have same : P898L3334S1O0.box = b := Option.some.inj (sourceP898L3334S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0016.rowP898L3334S1O0 p w inside
  · subst k
    have same : P898L3334S2O0.box = b := Option.some.inj (sourceP898L3334S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0016.rowP898L3334S2O0 p w inside
  · subst k
    have same : P898L3334S3O0.box = b := Option.some.inj (sourceP898L3334S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0016.rowP898L3334S3O0 p w inside
  · subst k
    have same : P898L3334S4O0.box = b := Option.some.inj (sourceP898L3334S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0016.rowP898L3334S4O0 p w inside
  · subst k
    have same : P898L3334S5O0.box = b := Option.some.inj (sourceP898L3334S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0016.rowP898L3334S5O0 p w inside
  · subst k
    have same : P898L3334S6O0.box = b := Option.some.inj (sourceP898L3334S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0016.rowP898L3334S6O0 p w inside
  · subst k
    have same : P898L3334S7O0.box = b := Option.some.inj (sourceP898L3334S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0016.rowP898L3334S7O0 p w inside
  · subst k
    have same : P898L3334S8O0.box = b := Option.some.inj (sourceP898L3334S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0016.rowP898L3334S8O0 p w inside
  · subst k
    have same : P898L3334S10O0.box = b := Option.some.inj (sourceP898L3334S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0016.rowP898L3334S10O0 p w inside
  · subst k
    have same : P898L3334S11O0.box = b := Option.some.inj (sourceP898L3334S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0016.rowP898L3334S11O0 p w inside
  · subst k
    have same : P898L3334S12O0.box = b := Option.some.inj (sourceP898L3334S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0016.rowP898L3334S12O0 p w inside
  · subst k
    have same : P898L3334S13O0.box = b := Option.some.inj (sourceP898L3334S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0016.rowP898L3334S13O0 p w inside
  · subst k
    have same : P898L3344S0O0.box = b := Option.some.inj (sourceP898L3344S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0016.rowP898L3344S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0016
