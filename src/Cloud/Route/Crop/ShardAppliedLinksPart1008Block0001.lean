import Cloud.Route.Crop.AppliedLinksPart1008Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart1008Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((1008,2515,3,0),P1008L2515S3O0.box),((1008,2965,0,0),P1008L2965S0O0.box),((1008,3042,0,0),P1008L3042S0O0.box),((1008,3042,1,0),P1008L3042S1O0.box),((1008,3042,2,0),P1008L3042S2O0.box),((1008,3042,3,0),P1008L3042S3O0.box),((1008,3042,4,0),P1008L3042S4O0.box),((1008,3043,0,0),P1008L3043S0O0.box),((1008,3043,1,0),P1008L3043S1O0.box),((1008,3043,2,0),P1008L3043S2O0.box),((1008,3043,3,0),P1008L3043S3O0.box),((1008,3043,4,0),P1008L3043S4O0.box),((1008,3043,5,0),P1008L3043S5O0.box),((1008,3043,6,0),P1008L3043S6O0.box),((1008,3044,0,0),P1008L3044S0O0.box),((1008,3044,3,0),P1008L3044S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP1008L2515S3O0 : source (1008,2515,3,0) = some P1008L2515S3O0.box := by decide +kernel
theorem sourceP1008L2965S0O0 : source (1008,2965,0,0) = some P1008L2965S0O0.box := by decide +kernel
theorem sourceP1008L3042S0O0 : source (1008,3042,0,0) = some P1008L3042S0O0.box := by decide +kernel
theorem sourceP1008L3042S1O0 : source (1008,3042,1,0) = some P1008L3042S1O0.box := by decide +kernel
theorem sourceP1008L3042S2O0 : source (1008,3042,2,0) = some P1008L3042S2O0.box := by decide +kernel
theorem sourceP1008L3042S3O0 : source (1008,3042,3,0) = some P1008L3042S3O0.box := by decide +kernel
theorem sourceP1008L3042S4O0 : source (1008,3042,4,0) = some P1008L3042S4O0.box := by decide +kernel
theorem sourceP1008L3043S0O0 : source (1008,3043,0,0) = some P1008L3043S0O0.box := by decide +kernel
theorem sourceP1008L3043S1O0 : source (1008,3043,1,0) = some P1008L3043S1O0.box := by decide +kernel
theorem sourceP1008L3043S2O0 : source (1008,3043,2,0) = some P1008L3043S2O0.box := by decide +kernel
theorem sourceP1008L3043S3O0 : source (1008,3043,3,0) = some P1008L3043S3O0.box := by decide +kernel
theorem sourceP1008L3043S4O0 : source (1008,3043,4,0) = some P1008L3043S4O0.box := by decide +kernel
theorem sourceP1008L3043S5O0 : source (1008,3043,5,0) = some P1008L3043S5O0.box := by decide +kernel
theorem sourceP1008L3043S6O0 : source (1008,3043,6,0) = some P1008L3043S6O0.box := by decide +kernel
theorem sourceP1008L3044S0O0 : source (1008,3044,0,0) = some P1008L3044S0O0.box := by decide +kernel
theorem sourceP1008L3044S3O0 : source (1008,3044,3,0) = some P1008L3044S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (1008,2515,3,0) ∨ k = (1008,2965,0,0) ∨ k = (1008,3042,0,0) ∨ k = (1008,3042,1,0) ∨ k = (1008,3042,2,0) ∨ k = (1008,3042,3,0) ∨ k = (1008,3042,4,0) ∨ k = (1008,3043,0,0) ∨ k = (1008,3043,1,0) ∨ k = (1008,3043,2,0) ∨ k = (1008,3043,3,0) ∨ k = (1008,3043,4,0) ∨ k = (1008,3043,5,0) ∨ k = (1008,3043,6,0) ∨ k = (1008,3044,0,0) ∨ k = (1008,3044,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target1008.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P1008L2515S3O0.box = b := Option.some.inj (sourceP1008L2515S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0001.rowP1008L2515S3O0 p w inside
  · subst k
    have same : P1008L2965S0O0.box = b := Option.some.inj (sourceP1008L2965S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0001.rowP1008L2965S0O0 p w inside
  · subst k
    have same : P1008L3042S0O0.box = b := Option.some.inj (sourceP1008L3042S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0001.rowP1008L3042S0O0 p w inside
  · subst k
    have same : P1008L3042S1O0.box = b := Option.some.inj (sourceP1008L3042S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0001.rowP1008L3042S1O0 p w inside
  · subst k
    have same : P1008L3042S2O0.box = b := Option.some.inj (sourceP1008L3042S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0001.rowP1008L3042S2O0 p w inside
  · subst k
    have same : P1008L3042S3O0.box = b := Option.some.inj (sourceP1008L3042S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0001.rowP1008L3042S3O0 p w inside
  · subst k
    have same : P1008L3042S4O0.box = b := Option.some.inj (sourceP1008L3042S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0001.rowP1008L3042S4O0 p w inside
  · subst k
    have same : P1008L3043S0O0.box = b := Option.some.inj (sourceP1008L3043S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0001.rowP1008L3043S0O0 p w inside
  · subst k
    have same : P1008L3043S1O0.box = b := Option.some.inj (sourceP1008L3043S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0001.rowP1008L3043S1O0 p w inside
  · subst k
    have same : P1008L3043S2O0.box = b := Option.some.inj (sourceP1008L3043S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0001.rowP1008L3043S2O0 p w inside
  · subst k
    have same : P1008L3043S3O0.box = b := Option.some.inj (sourceP1008L3043S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0001.rowP1008L3043S3O0 p w inside
  · subst k
    have same : P1008L3043S4O0.box = b := Option.some.inj (sourceP1008L3043S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0001.rowP1008L3043S4O0 p w inside
  · subst k
    have same : P1008L3043S5O0.box = b := Option.some.inj (sourceP1008L3043S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0001.rowP1008L3043S5O0 p w inside
  · subst k
    have same : P1008L3043S6O0.box = b := Option.some.inj (sourceP1008L3043S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0001.rowP1008L3043S6O0 p w inside
  · subst k
    have same : P1008L3044S0O0.box = b := Option.some.inj (sourceP1008L3044S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0001.rowP1008L3044S0O0 p w inside
  · subst k
    have same : P1008L3044S3O0.box = b := Option.some.inj (sourceP1008L3044S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart1008Block0001.rowP1008L3044S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart1008Block0001
