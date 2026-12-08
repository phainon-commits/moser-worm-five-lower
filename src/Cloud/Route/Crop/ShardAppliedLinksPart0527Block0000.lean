import Cloud.Route.Crop.AppliedLinksPart0527Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,258,0,0),P527L258S0O0.box),((527,258,2,0),P527L258S2O0.box),((527,326,0,0),P527L326S0O0.box),((527,326,1,0),P527L326S1O0.box),((527,326,2,0),P527L326S2O0.box),((527,326,3,0),P527L326S3O0.box),((527,326,4,0),P527L326S4O0.box),((527,326,5,0),P527L326S5O0.box),((527,326,6,0),P527L326S6O0.box),((527,328,0,0),P527L328S0O0.box),((527,328,1,0),P527L328S1O0.box),((527,328,2,0),P527L328S2O0.box),((527,328,3,0),P527L328S3O0.box),((527,328,4,0),P527L328S4O0.box),((527,328,5,0),P527L328S5O0.box),((527,328,6,0),P527L328S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L258S0O0 : source (527,258,0,0) = some P527L258S0O0.box := by decide +kernel
theorem sourceP527L258S2O0 : source (527,258,2,0) = some P527L258S2O0.box := by decide +kernel
theorem sourceP527L326S0O0 : source (527,326,0,0) = some P527L326S0O0.box := by decide +kernel
theorem sourceP527L326S1O0 : source (527,326,1,0) = some P527L326S1O0.box := by decide +kernel
theorem sourceP527L326S2O0 : source (527,326,2,0) = some P527L326S2O0.box := by decide +kernel
theorem sourceP527L326S3O0 : source (527,326,3,0) = some P527L326S3O0.box := by decide +kernel
theorem sourceP527L326S4O0 : source (527,326,4,0) = some P527L326S4O0.box := by decide +kernel
theorem sourceP527L326S5O0 : source (527,326,5,0) = some P527L326S5O0.box := by decide +kernel
theorem sourceP527L326S6O0 : source (527,326,6,0) = some P527L326S6O0.box := by decide +kernel
theorem sourceP527L328S0O0 : source (527,328,0,0) = some P527L328S0O0.box := by decide +kernel
theorem sourceP527L328S1O0 : source (527,328,1,0) = some P527L328S1O0.box := by decide +kernel
theorem sourceP527L328S2O0 : source (527,328,2,0) = some P527L328S2O0.box := by decide +kernel
theorem sourceP527L328S3O0 : source (527,328,3,0) = some P527L328S3O0.box := by decide +kernel
theorem sourceP527L328S4O0 : source (527,328,4,0) = some P527L328S4O0.box := by decide +kernel
theorem sourceP527L328S5O0 : source (527,328,5,0) = some P527L328S5O0.box := by decide +kernel
theorem sourceP527L328S6O0 : source (527,328,6,0) = some P527L328S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,258,0,0) ∨ k = (527,258,2,0) ∨ k = (527,326,0,0) ∨ k = (527,326,1,0) ∨ k = (527,326,2,0) ∨ k = (527,326,3,0) ∨ k = (527,326,4,0) ∨ k = (527,326,5,0) ∨ k = (527,326,6,0) ∨ k = (527,328,0,0) ∨ k = (527,328,1,0) ∨ k = (527,328,2,0) ∨ k = (527,328,3,0) ∨ k = (527,328,4,0) ∨ k = (527,328,5,0) ∨ k = (527,328,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L258S0O0.box = b := Option.some.inj (sourceP527L258S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0000.rowP527L258S0O0 p w inside
  · subst k
    have same : P527L258S2O0.box = b := Option.some.inj (sourceP527L258S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0000.rowP527L258S2O0 p w inside
  · subst k
    have same : P527L326S0O0.box = b := Option.some.inj (sourceP527L326S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0000.rowP527L326S0O0 p w inside
  · subst k
    have same : P527L326S1O0.box = b := Option.some.inj (sourceP527L326S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0000.rowP527L326S1O0 p w inside
  · subst k
    have same : P527L326S2O0.box = b := Option.some.inj (sourceP527L326S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0000.rowP527L326S2O0 p w inside
  · subst k
    have same : P527L326S3O0.box = b := Option.some.inj (sourceP527L326S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0000.rowP527L326S3O0 p w inside
  · subst k
    have same : P527L326S4O0.box = b := Option.some.inj (sourceP527L326S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0000.rowP527L326S4O0 p w inside
  · subst k
    have same : P527L326S5O0.box = b := Option.some.inj (sourceP527L326S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0000.rowP527L326S5O0 p w inside
  · subst k
    have same : P527L326S6O0.box = b := Option.some.inj (sourceP527L326S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0000.rowP527L326S6O0 p w inside
  · subst k
    have same : P527L328S0O0.box = b := Option.some.inj (sourceP527L328S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0000.rowP527L328S0O0 p w inside
  · subst k
    have same : P527L328S1O0.box = b := Option.some.inj (sourceP527L328S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0000.rowP527L328S1O0 p w inside
  · subst k
    have same : P527L328S2O0.box = b := Option.some.inj (sourceP527L328S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0000.rowP527L328S2O0 p w inside
  · subst k
    have same : P527L328S3O0.box = b := Option.some.inj (sourceP527L328S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0000.rowP527L328S3O0 p w inside
  · subst k
    have same : P527L328S4O0.box = b := Option.some.inj (sourceP527L328S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0000.rowP527L328S4O0 p w inside
  · subst k
    have same : P527L328S5O0.box = b := Option.some.inj (sourceP527L328S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0000.rowP527L328S5O0 p w inside
  · subst k
    have same : P527L328S6O0.box = b := Option.some.inj (sourceP527L328S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0000.rowP527L328S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0000
