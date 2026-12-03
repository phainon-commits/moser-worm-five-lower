import Cloud.Route.Crop.AppliedLinksPart0898Block0017
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0017
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((898,3344,1,0),P898L3344S1O0.box),((898,3344,2,0),P898L3344S2O0.box),((898,3344,3,0),P898L3344S3O0.box),((898,3344,4,0),P898L3344S4O0.box),((898,3344,5,0),P898L3344S5O0.box),((898,3344,6,0),P898L3344S6O0.box),((898,3358,0,0),P898L3358S0O0.box),((898,3358,1,0),P898L3358S1O0.box),((898,3358,2,0),P898L3358S2O0.box),((898,3358,3,0),P898L3358S3O0.box),((898,3387,0,0),P898L3387S0O0.box),((898,3387,1,0),P898L3387S1O0.box),((898,3387,2,0),P898L3387S2O0.box),((898,3390,0,0),P898L3390S0O0.box),((898,3390,1,0),P898L3390S1O0.box),((898,3390,3,0),P898L3390S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP898L3344S1O0 : source (898,3344,1,0) = some P898L3344S1O0.box := by decide +kernel
theorem sourceP898L3344S2O0 : source (898,3344,2,0) = some P898L3344S2O0.box := by decide +kernel
theorem sourceP898L3344S3O0 : source (898,3344,3,0) = some P898L3344S3O0.box := by decide +kernel
theorem sourceP898L3344S4O0 : source (898,3344,4,0) = some P898L3344S4O0.box := by decide +kernel
theorem sourceP898L3344S5O0 : source (898,3344,5,0) = some P898L3344S5O0.box := by decide +kernel
theorem sourceP898L3344S6O0 : source (898,3344,6,0) = some P898L3344S6O0.box := by decide +kernel
theorem sourceP898L3358S0O0 : source (898,3358,0,0) = some P898L3358S0O0.box := by decide +kernel
theorem sourceP898L3358S1O0 : source (898,3358,1,0) = some P898L3358S1O0.box := by decide +kernel
theorem sourceP898L3358S2O0 : source (898,3358,2,0) = some P898L3358S2O0.box := by decide +kernel
theorem sourceP898L3358S3O0 : source (898,3358,3,0) = some P898L3358S3O0.box := by decide +kernel
theorem sourceP898L3387S0O0 : source (898,3387,0,0) = some P898L3387S0O0.box := by decide +kernel
theorem sourceP898L3387S1O0 : source (898,3387,1,0) = some P898L3387S1O0.box := by decide +kernel
theorem sourceP898L3387S2O0 : source (898,3387,2,0) = some P898L3387S2O0.box := by decide +kernel
theorem sourceP898L3390S0O0 : source (898,3390,0,0) = some P898L3390S0O0.box := by decide +kernel
theorem sourceP898L3390S1O0 : source (898,3390,1,0) = some P898L3390S1O0.box := by decide +kernel
theorem sourceP898L3390S3O0 : source (898,3390,3,0) = some P898L3390S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (898,3344,1,0) ∨ k = (898,3344,2,0) ∨ k = (898,3344,3,0) ∨ k = (898,3344,4,0) ∨ k = (898,3344,5,0) ∨ k = (898,3344,6,0) ∨ k = (898,3358,0,0) ∨ k = (898,3358,1,0) ∨ k = (898,3358,2,0) ∨ k = (898,3358,3,0) ∨ k = (898,3387,0,0) ∨ k = (898,3387,1,0) ∨ k = (898,3387,2,0) ∨ k = (898,3390,0,0) ∨ k = (898,3390,1,0) ∨ k = (898,3390,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0898.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P898L3344S1O0.box = b := Option.some.inj (sourceP898L3344S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0017.rowP898L3344S1O0 p w inside
  · subst k
    have same : P898L3344S2O0.box = b := Option.some.inj (sourceP898L3344S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0017.rowP898L3344S2O0 p w inside
  · subst k
    have same : P898L3344S3O0.box = b := Option.some.inj (sourceP898L3344S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0017.rowP898L3344S3O0 p w inside
  · subst k
    have same : P898L3344S4O0.box = b := Option.some.inj (sourceP898L3344S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0017.rowP898L3344S4O0 p w inside
  · subst k
    have same : P898L3344S5O0.box = b := Option.some.inj (sourceP898L3344S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0017.rowP898L3344S5O0 p w inside
  · subst k
    have same : P898L3344S6O0.box = b := Option.some.inj (sourceP898L3344S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0017.rowP898L3344S6O0 p w inside
  · subst k
    have same : P898L3358S0O0.box = b := Option.some.inj (sourceP898L3358S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0017.rowP898L3358S0O0 p w inside
  · subst k
    have same : P898L3358S1O0.box = b := Option.some.inj (sourceP898L3358S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0017.rowP898L3358S1O0 p w inside
  · subst k
    have same : P898L3358S2O0.box = b := Option.some.inj (sourceP898L3358S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0017.rowP898L3358S2O0 p w inside
  · subst k
    have same : P898L3358S3O0.box = b := Option.some.inj (sourceP898L3358S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0017.rowP898L3358S3O0 p w inside
  · subst k
    have same : P898L3387S0O0.box = b := Option.some.inj (sourceP898L3387S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0017.rowP898L3387S0O0 p w inside
  · subst k
    have same : P898L3387S1O0.box = b := Option.some.inj (sourceP898L3387S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0017.rowP898L3387S1O0 p w inside
  · subst k
    have same : P898L3387S2O0.box = b := Option.some.inj (sourceP898L3387S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0017.rowP898L3387S2O0 p w inside
  · subst k
    have same : P898L3390S0O0.box = b := Option.some.inj (sourceP898L3390S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0017.rowP898L3390S0O0 p w inside
  · subst k
    have same : P898L3390S1O0.box = b := Option.some.inj (sourceP898L3390S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0017.rowP898L3390S1O0 p w inside
  · subst k
    have same : P898L3390S3O0.box = b := Option.some.inj (sourceP898L3390S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0017.rowP898L3390S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0017
