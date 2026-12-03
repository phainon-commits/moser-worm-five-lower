import Cloud.Route.Crop.AppliedLinksPart0364Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0364Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((364,863,2,0),P364L863S2O0.box),((364,863,4,0),P364L863S4O0.box),((364,905,1,0),P364L905S1O0.box),((364,907,0,0),P364L907S0O0.box),((364,907,1,0),P364L907S1O0.box),((364,907,5,0),P364L907S5O0.box),((364,1042,0,0),P364L1042S0O0.box),((364,1042,2,0),P364L1042S2O0.box),((364,1042,3,0),P364L1042S3O0.box),((364,1042,4,0),P364L1042S4O0.box),((364,1043,2,0),P364L1043S2O0.box),((364,1043,4,0),P364L1043S4O0.box),((364,1043,5,0),P364L1043S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP364L863S2O0 : source (364,863,2,0) = some P364L863S2O0.box := by decide +kernel
theorem sourceP364L863S4O0 : source (364,863,4,0) = some P364L863S4O0.box := by decide +kernel
theorem sourceP364L905S1O0 : source (364,905,1,0) = some P364L905S1O0.box := by decide +kernel
theorem sourceP364L907S0O0 : source (364,907,0,0) = some P364L907S0O0.box := by decide +kernel
theorem sourceP364L907S1O0 : source (364,907,1,0) = some P364L907S1O0.box := by decide +kernel
theorem sourceP364L907S5O0 : source (364,907,5,0) = some P364L907S5O0.box := by decide +kernel
theorem sourceP364L1042S0O0 : source (364,1042,0,0) = some P364L1042S0O0.box := by decide +kernel
theorem sourceP364L1042S2O0 : source (364,1042,2,0) = some P364L1042S2O0.box := by decide +kernel
theorem sourceP364L1042S3O0 : source (364,1042,3,0) = some P364L1042S3O0.box := by decide +kernel
theorem sourceP364L1042S4O0 : source (364,1042,4,0) = some P364L1042S4O0.box := by decide +kernel
theorem sourceP364L1043S2O0 : source (364,1043,2,0) = some P364L1043S2O0.box := by decide +kernel
theorem sourceP364L1043S4O0 : source (364,1043,4,0) = some P364L1043S4O0.box := by decide +kernel
theorem sourceP364L1043S5O0 : source (364,1043,5,0) = some P364L1043S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (364,863,2,0) ∨ k = (364,863,4,0) ∨ k = (364,905,1,0) ∨ k = (364,907,0,0) ∨ k = (364,907,1,0) ∨ k = (364,907,5,0) ∨ k = (364,1042,0,0) ∨ k = (364,1042,2,0) ∨ k = (364,1042,3,0) ∨ k = (364,1042,4,0) ∨ k = (364,1043,2,0) ∨ k = (364,1043,4,0) ∨ k = (364,1043,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0364.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12
  · subst k
    have same : P364L863S2O0.box = b := Option.some.inj (sourceP364L863S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0001.rowP364L863S2O0 p w inside
  · subst k
    have same : P364L863S4O0.box = b := Option.some.inj (sourceP364L863S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0001.rowP364L863S4O0 p w inside
  · subst k
    have same : P364L905S1O0.box = b := Option.some.inj (sourceP364L905S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0001.rowP364L905S1O0 p w inside
  · subst k
    have same : P364L907S0O0.box = b := Option.some.inj (sourceP364L907S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0001.rowP364L907S0O0 p w inside
  · subst k
    have same : P364L907S1O0.box = b := Option.some.inj (sourceP364L907S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0001.rowP364L907S1O0 p w inside
  · subst k
    have same : P364L907S5O0.box = b := Option.some.inj (sourceP364L907S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0001.rowP364L907S5O0 p w inside
  · subst k
    have same : P364L1042S0O0.box = b := Option.some.inj (sourceP364L1042S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0001.rowP364L1042S0O0 p w inside
  · subst k
    have same : P364L1042S2O0.box = b := Option.some.inj (sourceP364L1042S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0001.rowP364L1042S2O0 p w inside
  · subst k
    have same : P364L1042S3O0.box = b := Option.some.inj (sourceP364L1042S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0001.rowP364L1042S3O0 p w inside
  · subst k
    have same : P364L1042S4O0.box = b := Option.some.inj (sourceP364L1042S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0001.rowP364L1042S4O0 p w inside
  · subst k
    have same : P364L1043S2O0.box = b := Option.some.inj (sourceP364L1043S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0001.rowP364L1043S2O0 p w inside
  · subst k
    have same : P364L1043S4O0.box = b := Option.some.inj (sourceP364L1043S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0001.rowP364L1043S4O0 p w inside
  · subst k
    have same : P364L1043S5O0.box = b := Option.some.inj (sourceP364L1043S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0364Block0001.rowP364L1043S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0364Block0001
