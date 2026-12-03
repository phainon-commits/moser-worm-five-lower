import Cloud.Route.Crop.AppliedLinksPart0384Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0384Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((384,988,1,0),P384L988S1O0.box),((384,988,2,0),P384L988S2O0.box),((384,988,3,0),P384L988S3O0.box),((384,988,4,0),P384L988S4O0.box),((384,988,5,0),P384L988S5O0.box),((384,988,6,0),P384L988S6O0.box),((384,988,7,0),P384L988S7O0.box),((384,988,8,0),P384L988S8O0.box),((384,1001,0,0),P384L1001S0O0.box),((384,1001,1,0),P384L1001S1O0.box),((384,1227,0,0),P384L1227S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP384L988S1O0 : source (384,988,1,0) = some P384L988S1O0.box := by decide +kernel
theorem sourceP384L988S2O0 : source (384,988,2,0) = some P384L988S2O0.box := by decide +kernel
theorem sourceP384L988S3O0 : source (384,988,3,0) = some P384L988S3O0.box := by decide +kernel
theorem sourceP384L988S4O0 : source (384,988,4,0) = some P384L988S4O0.box := by decide +kernel
theorem sourceP384L988S5O0 : source (384,988,5,0) = some P384L988S5O0.box := by decide +kernel
theorem sourceP384L988S6O0 : source (384,988,6,0) = some P384L988S6O0.box := by decide +kernel
theorem sourceP384L988S7O0 : source (384,988,7,0) = some P384L988S7O0.box := by decide +kernel
theorem sourceP384L988S8O0 : source (384,988,8,0) = some P384L988S8O0.box := by decide +kernel
theorem sourceP384L1001S0O0 : source (384,1001,0,0) = some P384L1001S0O0.box := by decide +kernel
theorem sourceP384L1001S1O0 : source (384,1001,1,0) = some P384L1001S1O0.box := by decide +kernel
theorem sourceP384L1227S0O0 : source (384,1227,0,0) = some P384L1227S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (384,988,1,0) ∨ k = (384,988,2,0) ∨ k = (384,988,3,0) ∨ k = (384,988,4,0) ∨ k = (384,988,5,0) ∨ k = (384,988,6,0) ∨ k = (384,988,7,0) ∨ k = (384,988,8,0) ∨ k = (384,1001,0,0) ∨ k = (384,1001,1,0) ∨ k = (384,1227,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0384.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · subst k
    have same : P384L988S1O0.box = b := Option.some.inj (sourceP384L988S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0001.rowP384L988S1O0 p w inside
  · subst k
    have same : P384L988S2O0.box = b := Option.some.inj (sourceP384L988S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0001.rowP384L988S2O0 p w inside
  · subst k
    have same : P384L988S3O0.box = b := Option.some.inj (sourceP384L988S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0001.rowP384L988S3O0 p w inside
  · subst k
    have same : P384L988S4O0.box = b := Option.some.inj (sourceP384L988S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0001.rowP384L988S4O0 p w inside
  · subst k
    have same : P384L988S5O0.box = b := Option.some.inj (sourceP384L988S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0001.rowP384L988S5O0 p w inside
  · subst k
    have same : P384L988S6O0.box = b := Option.some.inj (sourceP384L988S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0001.rowP384L988S6O0 p w inside
  · subst k
    have same : P384L988S7O0.box = b := Option.some.inj (sourceP384L988S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0001.rowP384L988S7O0 p w inside
  · subst k
    have same : P384L988S8O0.box = b := Option.some.inj (sourceP384L988S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0001.rowP384L988S8O0 p w inside
  · subst k
    have same : P384L1001S0O0.box = b := Option.some.inj (sourceP384L1001S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0001.rowP384L1001S0O0 p w inside
  · subst k
    have same : P384L1001S1O0.box = b := Option.some.inj (sourceP384L1001S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0001.rowP384L1001S1O0 p w inside
  · subst k
    have same : P384L1227S0O0.box = b := Option.some.inj (sourceP384L1227S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0001.rowP384L1227S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0384Block0001
