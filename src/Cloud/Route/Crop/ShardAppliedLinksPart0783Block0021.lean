import Cloud.Route.Crop.AppliedLinksPart0783Block0021
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0021
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,1980,3,0),P783L1980S3O0.box),((783,1980,4,0),P783L1980S4O0.box),((783,1980,5,0),P783L1980S5O0.box),((783,2018,0,0),P783L2018S0O0.box),((783,2018,1,0),P783L2018S1O0.box),((783,2018,2,0),P783L2018S2O0.box),((783,2018,3,0),P783L2018S3O0.box),((783,2018,4,0),P783L2018S4O0.box),((783,2018,5,0),P783L2018S5O0.box),((783,2018,6,0),P783L2018S6O0.box),((783,2018,7,0),P783L2018S7O0.box),((783,2034,1,0),P783L2034S1O0.box),((783,2034,3,0),P783L2034S3O0.box),((783,2034,5,0),P783L2034S5O0.box),((783,2034,9,0),P783L2034S9O0.box),((783,2034,11,0),P783L2034S11O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L1980S3O0 : source (783,1980,3,0) = some P783L1980S3O0.box := by decide +kernel
theorem sourceP783L1980S4O0 : source (783,1980,4,0) = some P783L1980S4O0.box := by decide +kernel
theorem sourceP783L1980S5O0 : source (783,1980,5,0) = some P783L1980S5O0.box := by decide +kernel
theorem sourceP783L2018S0O0 : source (783,2018,0,0) = some P783L2018S0O0.box := by decide +kernel
theorem sourceP783L2018S1O0 : source (783,2018,1,0) = some P783L2018S1O0.box := by decide +kernel
theorem sourceP783L2018S2O0 : source (783,2018,2,0) = some P783L2018S2O0.box := by decide +kernel
theorem sourceP783L2018S3O0 : source (783,2018,3,0) = some P783L2018S3O0.box := by decide +kernel
theorem sourceP783L2018S4O0 : source (783,2018,4,0) = some P783L2018S4O0.box := by decide +kernel
theorem sourceP783L2018S5O0 : source (783,2018,5,0) = some P783L2018S5O0.box := by decide +kernel
theorem sourceP783L2018S6O0 : source (783,2018,6,0) = some P783L2018S6O0.box := by decide +kernel
theorem sourceP783L2018S7O0 : source (783,2018,7,0) = some P783L2018S7O0.box := by decide +kernel
theorem sourceP783L2034S1O0 : source (783,2034,1,0) = some P783L2034S1O0.box := by decide +kernel
theorem sourceP783L2034S3O0 : source (783,2034,3,0) = some P783L2034S3O0.box := by decide +kernel
theorem sourceP783L2034S5O0 : source (783,2034,5,0) = some P783L2034S5O0.box := by decide +kernel
theorem sourceP783L2034S9O0 : source (783,2034,9,0) = some P783L2034S9O0.box := by decide +kernel
theorem sourceP783L2034S11O0 : source (783,2034,11,0) = some P783L2034S11O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,1980,3,0) ∨ k = (783,1980,4,0) ∨ k = (783,1980,5,0) ∨ k = (783,2018,0,0) ∨ k = (783,2018,1,0) ∨ k = (783,2018,2,0) ∨ k = (783,2018,3,0) ∨ k = (783,2018,4,0) ∨ k = (783,2018,5,0) ∨ k = (783,2018,6,0) ∨ k = (783,2018,7,0) ∨ k = (783,2034,1,0) ∨ k = (783,2034,3,0) ∨ k = (783,2034,5,0) ∨ k = (783,2034,9,0) ∨ k = (783,2034,11,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L1980S3O0.box = b := Option.some.inj (sourceP783L1980S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0021.rowP783L1980S3O0 p w inside
  · subst k
    have same : P783L1980S4O0.box = b := Option.some.inj (sourceP783L1980S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0021.rowP783L1980S4O0 p w inside
  · subst k
    have same : P783L1980S5O0.box = b := Option.some.inj (sourceP783L1980S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0021.rowP783L1980S5O0 p w inside
  · subst k
    have same : P783L2018S0O0.box = b := Option.some.inj (sourceP783L2018S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0021.rowP783L2018S0O0 p w inside
  · subst k
    have same : P783L2018S1O0.box = b := Option.some.inj (sourceP783L2018S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0021.rowP783L2018S1O0 p w inside
  · subst k
    have same : P783L2018S2O0.box = b := Option.some.inj (sourceP783L2018S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0021.rowP783L2018S2O0 p w inside
  · subst k
    have same : P783L2018S3O0.box = b := Option.some.inj (sourceP783L2018S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0021.rowP783L2018S3O0 p w inside
  · subst k
    have same : P783L2018S4O0.box = b := Option.some.inj (sourceP783L2018S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0021.rowP783L2018S4O0 p w inside
  · subst k
    have same : P783L2018S5O0.box = b := Option.some.inj (sourceP783L2018S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0021.rowP783L2018S5O0 p w inside
  · subst k
    have same : P783L2018S6O0.box = b := Option.some.inj (sourceP783L2018S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0021.rowP783L2018S6O0 p w inside
  · subst k
    have same : P783L2018S7O0.box = b := Option.some.inj (sourceP783L2018S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0021.rowP783L2018S7O0 p w inside
  · subst k
    have same : P783L2034S1O0.box = b := Option.some.inj (sourceP783L2034S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0021.rowP783L2034S1O0 p w inside
  · subst k
    have same : P783L2034S3O0.box = b := Option.some.inj (sourceP783L2034S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0021.rowP783L2034S3O0 p w inside
  · subst k
    have same : P783L2034S5O0.box = b := Option.some.inj (sourceP783L2034S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0021.rowP783L2034S5O0 p w inside
  · subst k
    have same : P783L2034S9O0.box = b := Option.some.inj (sourceP783L2034S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0021.rowP783L2034S9O0 p w inside
  · subst k
    have same : P783L2034S11O0.box = b := Option.some.inj (sourceP783L2034S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0021.rowP783L2034S11O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0021
