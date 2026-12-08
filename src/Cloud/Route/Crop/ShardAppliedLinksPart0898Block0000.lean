import Cloud.Route.Crop.AppliedLinksPart0898Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((898,649,0,0),P898L649S0O0.box),((898,649,2,0),P898L649S2O0.box),((898,649,3,0),P898L649S3O0.box),((898,649,5,0),P898L649S5O0.box),((898,649,9,0),P898L649S9O0.box),((898,649,10,0),P898L649S10O0.box),((898,649,11,0),P898L649S11O0.box),((898,649,12,0),P898L649S12O0.box),((898,651,2,0),P898L651S2O0.box),((898,651,3,0),P898L651S3O0.box),((898,651,4,0),P898L651S4O0.box),((898,651,5,0),P898L651S5O0.box),((898,651,6,0),P898L651S6O0.box),((898,651,8,0),P898L651S8O0.box),((898,651,9,0),P898L651S9O0.box),((898,651,10,0),P898L651S10O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP898L649S0O0 : source (898,649,0,0) = some P898L649S0O0.box := by decide +kernel
theorem sourceP898L649S2O0 : source (898,649,2,0) = some P898L649S2O0.box := by decide +kernel
theorem sourceP898L649S3O0 : source (898,649,3,0) = some P898L649S3O0.box := by decide +kernel
theorem sourceP898L649S5O0 : source (898,649,5,0) = some P898L649S5O0.box := by decide +kernel
theorem sourceP898L649S9O0 : source (898,649,9,0) = some P898L649S9O0.box := by decide +kernel
theorem sourceP898L649S10O0 : source (898,649,10,0) = some P898L649S10O0.box := by decide +kernel
theorem sourceP898L649S11O0 : source (898,649,11,0) = some P898L649S11O0.box := by decide +kernel
theorem sourceP898L649S12O0 : source (898,649,12,0) = some P898L649S12O0.box := by decide +kernel
theorem sourceP898L651S2O0 : source (898,651,2,0) = some P898L651S2O0.box := by decide +kernel
theorem sourceP898L651S3O0 : source (898,651,3,0) = some P898L651S3O0.box := by decide +kernel
theorem sourceP898L651S4O0 : source (898,651,4,0) = some P898L651S4O0.box := by decide +kernel
theorem sourceP898L651S5O0 : source (898,651,5,0) = some P898L651S5O0.box := by decide +kernel
theorem sourceP898L651S6O0 : source (898,651,6,0) = some P898L651S6O0.box := by decide +kernel
theorem sourceP898L651S8O0 : source (898,651,8,0) = some P898L651S8O0.box := by decide +kernel
theorem sourceP898L651S9O0 : source (898,651,9,0) = some P898L651S9O0.box := by decide +kernel
theorem sourceP898L651S10O0 : source (898,651,10,0) = some P898L651S10O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (898,649,0,0) ∨ k = (898,649,2,0) ∨ k = (898,649,3,0) ∨ k = (898,649,5,0) ∨ k = (898,649,9,0) ∨ k = (898,649,10,0) ∨ k = (898,649,11,0) ∨ k = (898,649,12,0) ∨ k = (898,651,2,0) ∨ k = (898,651,3,0) ∨ k = (898,651,4,0) ∨ k = (898,651,5,0) ∨ k = (898,651,6,0) ∨ k = (898,651,8,0) ∨ k = (898,651,9,0) ∨ k = (898,651,10,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0898.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P898L649S0O0.box = b := Option.some.inj (sourceP898L649S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0000.rowP898L649S0O0 p w inside
  · subst k
    have same : P898L649S2O0.box = b := Option.some.inj (sourceP898L649S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0000.rowP898L649S2O0 p w inside
  · subst k
    have same : P898L649S3O0.box = b := Option.some.inj (sourceP898L649S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0000.rowP898L649S3O0 p w inside
  · subst k
    have same : P898L649S5O0.box = b := Option.some.inj (sourceP898L649S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0000.rowP898L649S5O0 p w inside
  · subst k
    have same : P898L649S9O0.box = b := Option.some.inj (sourceP898L649S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0000.rowP898L649S9O0 p w inside
  · subst k
    have same : P898L649S10O0.box = b := Option.some.inj (sourceP898L649S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0000.rowP898L649S10O0 p w inside
  · subst k
    have same : P898L649S11O0.box = b := Option.some.inj (sourceP898L649S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0000.rowP898L649S11O0 p w inside
  · subst k
    have same : P898L649S12O0.box = b := Option.some.inj (sourceP898L649S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0000.rowP898L649S12O0 p w inside
  · subst k
    have same : P898L651S2O0.box = b := Option.some.inj (sourceP898L651S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0000.rowP898L651S2O0 p w inside
  · subst k
    have same : P898L651S3O0.box = b := Option.some.inj (sourceP898L651S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0000.rowP898L651S3O0 p w inside
  · subst k
    have same : P898L651S4O0.box = b := Option.some.inj (sourceP898L651S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0000.rowP898L651S4O0 p w inside
  · subst k
    have same : P898L651S5O0.box = b := Option.some.inj (sourceP898L651S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0000.rowP898L651S5O0 p w inside
  · subst k
    have same : P898L651S6O0.box = b := Option.some.inj (sourceP898L651S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0000.rowP898L651S6O0 p w inside
  · subst k
    have same : P898L651S8O0.box = b := Option.some.inj (sourceP898L651S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0000.rowP898L651S8O0 p w inside
  · subst k
    have same : P898L651S9O0.box = b := Option.some.inj (sourceP898L651S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0000.rowP898L651S9O0 p w inside
  · subst k
    have same : P898L651S10O0.box = b := Option.some.inj (sourceP898L651S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0000.rowP898L651S10O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0000
