import Cloud.Route.Crop.AppliedLinksPart0366Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0366Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((366,6215,2,0),P366L6215S2O0.box),((366,6362,0,0),P366L6362S0O0.box),((366,6362,1,0),P366L6362S1O0.box),((366,6735,0,0),P366L6735S0O0.box),((366,6735,2,0),P366L6735S2O0.box),((366,6822,0,0),P366L6822S0O0.box),((366,6894,2,0),P366L6894S2O0.box),((366,6894,3,0),P366L6894S3O0.box),((366,6894,4,0),P366L6894S4O0.box),((366,6946,1,0),P366L6946S1O0.box),((366,6946,2,0),P366L6946S2O0.box),((366,6946,3,0),P366L6946S3O0.box),((366,6946,4,0),P366L6946S4O0.box),((366,6955,0,0),P366L6955S0O0.box),((366,6955,1,0),P366L6955S1O0.box),((366,6955,2,0),P366L6955S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP366L6215S2O0 : source (366,6215,2,0) = some P366L6215S2O0.box := by decide +kernel
theorem sourceP366L6362S0O0 : source (366,6362,0,0) = some P366L6362S0O0.box := by decide +kernel
theorem sourceP366L6362S1O0 : source (366,6362,1,0) = some P366L6362S1O0.box := by decide +kernel
theorem sourceP366L6735S0O0 : source (366,6735,0,0) = some P366L6735S0O0.box := by decide +kernel
theorem sourceP366L6735S2O0 : source (366,6735,2,0) = some P366L6735S2O0.box := by decide +kernel
theorem sourceP366L6822S0O0 : source (366,6822,0,0) = some P366L6822S0O0.box := by decide +kernel
theorem sourceP366L6894S2O0 : source (366,6894,2,0) = some P366L6894S2O0.box := by decide +kernel
theorem sourceP366L6894S3O0 : source (366,6894,3,0) = some P366L6894S3O0.box := by decide +kernel
theorem sourceP366L6894S4O0 : source (366,6894,4,0) = some P366L6894S4O0.box := by decide +kernel
theorem sourceP366L6946S1O0 : source (366,6946,1,0) = some P366L6946S1O0.box := by decide +kernel
theorem sourceP366L6946S2O0 : source (366,6946,2,0) = some P366L6946S2O0.box := by decide +kernel
theorem sourceP366L6946S3O0 : source (366,6946,3,0) = some P366L6946S3O0.box := by decide +kernel
theorem sourceP366L6946S4O0 : source (366,6946,4,0) = some P366L6946S4O0.box := by decide +kernel
theorem sourceP366L6955S0O0 : source (366,6955,0,0) = some P366L6955S0O0.box := by decide +kernel
theorem sourceP366L6955S1O0 : source (366,6955,1,0) = some P366L6955S1O0.box := by decide +kernel
theorem sourceP366L6955S2O0 : source (366,6955,2,0) = some P366L6955S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (366,6215,2,0) ∨ k = (366,6362,0,0) ∨ k = (366,6362,1,0) ∨ k = (366,6735,0,0) ∨ k = (366,6735,2,0) ∨ k = (366,6822,0,0) ∨ k = (366,6894,2,0) ∨ k = (366,6894,3,0) ∨ k = (366,6894,4,0) ∨ k = (366,6946,1,0) ∨ k = (366,6946,2,0) ∨ k = (366,6946,3,0) ∨ k = (366,6946,4,0) ∨ k = (366,6955,0,0) ∨ k = (366,6955,1,0) ∨ k = (366,6955,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0366.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P366L6215S2O0.box = b := Option.some.inj (sourceP366L6215S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0005.rowP366L6215S2O0 p w inside
  · subst k
    have same : P366L6362S0O0.box = b := Option.some.inj (sourceP366L6362S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0005.rowP366L6362S0O0 p w inside
  · subst k
    have same : P366L6362S1O0.box = b := Option.some.inj (sourceP366L6362S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0005.rowP366L6362S1O0 p w inside
  · subst k
    have same : P366L6735S0O0.box = b := Option.some.inj (sourceP366L6735S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0005.rowP366L6735S0O0 p w inside
  · subst k
    have same : P366L6735S2O0.box = b := Option.some.inj (sourceP366L6735S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0005.rowP366L6735S2O0 p w inside
  · subst k
    have same : P366L6822S0O0.box = b := Option.some.inj (sourceP366L6822S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0005.rowP366L6822S0O0 p w inside
  · subst k
    have same : P366L6894S2O0.box = b := Option.some.inj (sourceP366L6894S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0005.rowP366L6894S2O0 p w inside
  · subst k
    have same : P366L6894S3O0.box = b := Option.some.inj (sourceP366L6894S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0005.rowP366L6894S3O0 p w inside
  · subst k
    have same : P366L6894S4O0.box = b := Option.some.inj (sourceP366L6894S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0005.rowP366L6894S4O0 p w inside
  · subst k
    have same : P366L6946S1O0.box = b := Option.some.inj (sourceP366L6946S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0005.rowP366L6946S1O0 p w inside
  · subst k
    have same : P366L6946S2O0.box = b := Option.some.inj (sourceP366L6946S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0005.rowP366L6946S2O0 p w inside
  · subst k
    have same : P366L6946S3O0.box = b := Option.some.inj (sourceP366L6946S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0005.rowP366L6946S3O0 p w inside
  · subst k
    have same : P366L6946S4O0.box = b := Option.some.inj (sourceP366L6946S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0005.rowP366L6946S4O0 p w inside
  · subst k
    have same : P366L6955S0O0.box = b := Option.some.inj (sourceP366L6955S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0005.rowP366L6955S0O0 p w inside
  · subst k
    have same : P366L6955S1O0.box = b := Option.some.inj (sourceP366L6955S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0005.rowP366L6955S1O0 p w inside
  · subst k
    have same : P366L6955S2O0.box = b := Option.some.inj (sourceP366L6955S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0005.rowP366L6955S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0366Block0005
