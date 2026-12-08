import Cloud.Route.Crop.AppliedLinksPart0898Block0018
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0018
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((898,3457,0,0),P898L3457S0O0.box),((898,3457,1,0),P898L3457S1O0.box),((898,3457,2,0),P898L3457S2O0.box),((898,3457,3,0),P898L3457S3O0.box),((898,3457,4,0),P898L3457S4O0.box),((898,3475,0,0),P898L3475S0O0.box),((898,3475,1,0),P898L3475S1O0.box),((898,3475,2,0),P898L3475S2O0.box),((898,3475,3,0),P898L3475S3O0.box),((898,3475,4,0),P898L3475S4O0.box),((898,3486,0,0),P898L3486S0O0.box),((898,3486,1,0),P898L3486S1O0.box),((898,3508,0,0),P898L3508S0O0.box),((898,3508,1,0),P898L3508S1O0.box),((898,3508,2,0),P898L3508S2O0.box),((898,3508,3,0),P898L3508S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP898L3457S0O0 : source (898,3457,0,0) = some P898L3457S0O0.box := by decide +kernel
theorem sourceP898L3457S1O0 : source (898,3457,1,0) = some P898L3457S1O0.box := by decide +kernel
theorem sourceP898L3457S2O0 : source (898,3457,2,0) = some P898L3457S2O0.box := by decide +kernel
theorem sourceP898L3457S3O0 : source (898,3457,3,0) = some P898L3457S3O0.box := by decide +kernel
theorem sourceP898L3457S4O0 : source (898,3457,4,0) = some P898L3457S4O0.box := by decide +kernel
theorem sourceP898L3475S0O0 : source (898,3475,0,0) = some P898L3475S0O0.box := by decide +kernel
theorem sourceP898L3475S1O0 : source (898,3475,1,0) = some P898L3475S1O0.box := by decide +kernel
theorem sourceP898L3475S2O0 : source (898,3475,2,0) = some P898L3475S2O0.box := by decide +kernel
theorem sourceP898L3475S3O0 : source (898,3475,3,0) = some P898L3475S3O0.box := by decide +kernel
theorem sourceP898L3475S4O0 : source (898,3475,4,0) = some P898L3475S4O0.box := by decide +kernel
theorem sourceP898L3486S0O0 : source (898,3486,0,0) = some P898L3486S0O0.box := by decide +kernel
theorem sourceP898L3486S1O0 : source (898,3486,1,0) = some P898L3486S1O0.box := by decide +kernel
theorem sourceP898L3508S0O0 : source (898,3508,0,0) = some P898L3508S0O0.box := by decide +kernel
theorem sourceP898L3508S1O0 : source (898,3508,1,0) = some P898L3508S1O0.box := by decide +kernel
theorem sourceP898L3508S2O0 : source (898,3508,2,0) = some P898L3508S2O0.box := by decide +kernel
theorem sourceP898L3508S3O0 : source (898,3508,3,0) = some P898L3508S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (898,3457,0,0) ∨ k = (898,3457,1,0) ∨ k = (898,3457,2,0) ∨ k = (898,3457,3,0) ∨ k = (898,3457,4,0) ∨ k = (898,3475,0,0) ∨ k = (898,3475,1,0) ∨ k = (898,3475,2,0) ∨ k = (898,3475,3,0) ∨ k = (898,3475,4,0) ∨ k = (898,3486,0,0) ∨ k = (898,3486,1,0) ∨ k = (898,3508,0,0) ∨ k = (898,3508,1,0) ∨ k = (898,3508,2,0) ∨ k = (898,3508,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0898.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P898L3457S0O0.box = b := Option.some.inj (sourceP898L3457S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0018.rowP898L3457S0O0 p w inside
  · subst k
    have same : P898L3457S1O0.box = b := Option.some.inj (sourceP898L3457S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0018.rowP898L3457S1O0 p w inside
  · subst k
    have same : P898L3457S2O0.box = b := Option.some.inj (sourceP898L3457S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0018.rowP898L3457S2O0 p w inside
  · subst k
    have same : P898L3457S3O0.box = b := Option.some.inj (sourceP898L3457S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0018.rowP898L3457S3O0 p w inside
  · subst k
    have same : P898L3457S4O0.box = b := Option.some.inj (sourceP898L3457S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0018.rowP898L3457S4O0 p w inside
  · subst k
    have same : P898L3475S0O0.box = b := Option.some.inj (sourceP898L3475S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0018.rowP898L3475S0O0 p w inside
  · subst k
    have same : P898L3475S1O0.box = b := Option.some.inj (sourceP898L3475S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0018.rowP898L3475S1O0 p w inside
  · subst k
    have same : P898L3475S2O0.box = b := Option.some.inj (sourceP898L3475S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0018.rowP898L3475S2O0 p w inside
  · subst k
    have same : P898L3475S3O0.box = b := Option.some.inj (sourceP898L3475S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0018.rowP898L3475S3O0 p w inside
  · subst k
    have same : P898L3475S4O0.box = b := Option.some.inj (sourceP898L3475S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0018.rowP898L3475S4O0 p w inside
  · subst k
    have same : P898L3486S0O0.box = b := Option.some.inj (sourceP898L3486S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0018.rowP898L3486S0O0 p w inside
  · subst k
    have same : P898L3486S1O0.box = b := Option.some.inj (sourceP898L3486S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0018.rowP898L3486S1O0 p w inside
  · subst k
    have same : P898L3508S0O0.box = b := Option.some.inj (sourceP898L3508S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0018.rowP898L3508S0O0 p w inside
  · subst k
    have same : P898L3508S1O0.box = b := Option.some.inj (sourceP898L3508S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0018.rowP898L3508S1O0 p w inside
  · subst k
    have same : P898L3508S2O0.box = b := Option.some.inj (sourceP898L3508S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0018.rowP898L3508S2O0 p w inside
  · subst k
    have same : P898L3508S3O0.box = b := Option.some.inj (sourceP898L3508S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0018.rowP898L3508S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0018
