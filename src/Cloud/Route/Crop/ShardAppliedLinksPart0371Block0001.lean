import Cloud.Route.Crop.AppliedLinksPart0371Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0371Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((371,517,0,0),P371L517S0O0.box),((371,517,4,0),P371L517S4O0.box),((371,517,5,0),P371L517S5O0.box),((371,542,0,0),P371L542S0O0.box),((371,542,1,0),P371L542S1O0.box),((371,542,2,0),P371L542S2O0.box),((371,542,3,0),P371L542S3O0.box),((371,1011,0,0),P371L1011S0O0.box),((371,1011,2,0),P371L1011S2O0.box),((371,1011,3,0),P371L1011S3O0.box),((371,1011,4,0),P371L1011S4O0.box),((371,1011,5,0),P371L1011S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP371L517S0O0 : source (371,517,0,0) = some P371L517S0O0.box := by decide +kernel
theorem sourceP371L517S4O0 : source (371,517,4,0) = some P371L517S4O0.box := by decide +kernel
theorem sourceP371L517S5O0 : source (371,517,5,0) = some P371L517S5O0.box := by decide +kernel
theorem sourceP371L542S0O0 : source (371,542,0,0) = some P371L542S0O0.box := by decide +kernel
theorem sourceP371L542S1O0 : source (371,542,1,0) = some P371L542S1O0.box := by decide +kernel
theorem sourceP371L542S2O0 : source (371,542,2,0) = some P371L542S2O0.box := by decide +kernel
theorem sourceP371L542S3O0 : source (371,542,3,0) = some P371L542S3O0.box := by decide +kernel
theorem sourceP371L1011S0O0 : source (371,1011,0,0) = some P371L1011S0O0.box := by decide +kernel
theorem sourceP371L1011S2O0 : source (371,1011,2,0) = some P371L1011S2O0.box := by decide +kernel
theorem sourceP371L1011S3O0 : source (371,1011,3,0) = some P371L1011S3O0.box := by decide +kernel
theorem sourceP371L1011S4O0 : source (371,1011,4,0) = some P371L1011S4O0.box := by decide +kernel
theorem sourceP371L1011S5O0 : source (371,1011,5,0) = some P371L1011S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (371,517,0,0) ∨ k = (371,517,4,0) ∨ k = (371,517,5,0) ∨ k = (371,542,0,0) ∨ k = (371,542,1,0) ∨ k = (371,542,2,0) ∨ k = (371,542,3,0) ∨ k = (371,1011,0,0) ∨ k = (371,1011,2,0) ∨ k = (371,1011,3,0) ∨ k = (371,1011,4,0) ∨ k = (371,1011,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0371.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · subst k
    have same : P371L517S0O0.box = b := Option.some.inj (sourceP371L517S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0001.rowP371L517S0O0 p w inside
  · subst k
    have same : P371L517S4O0.box = b := Option.some.inj (sourceP371L517S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0001.rowP371L517S4O0 p w inside
  · subst k
    have same : P371L517S5O0.box = b := Option.some.inj (sourceP371L517S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0001.rowP371L517S5O0 p w inside
  · subst k
    have same : P371L542S0O0.box = b := Option.some.inj (sourceP371L542S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0001.rowP371L542S0O0 p w inside
  · subst k
    have same : P371L542S1O0.box = b := Option.some.inj (sourceP371L542S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0001.rowP371L542S1O0 p w inside
  · subst k
    have same : P371L542S2O0.box = b := Option.some.inj (sourceP371L542S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0001.rowP371L542S2O0 p w inside
  · subst k
    have same : P371L542S3O0.box = b := Option.some.inj (sourceP371L542S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0001.rowP371L542S3O0 p w inside
  · subst k
    have same : P371L1011S0O0.box = b := Option.some.inj (sourceP371L1011S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0001.rowP371L1011S0O0 p w inside
  · subst k
    have same : P371L1011S2O0.box = b := Option.some.inj (sourceP371L1011S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0001.rowP371L1011S2O0 p w inside
  · subst k
    have same : P371L1011S3O0.box = b := Option.some.inj (sourceP371L1011S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0001.rowP371L1011S3O0 p w inside
  · subst k
    have same : P371L1011S4O0.box = b := Option.some.inj (sourceP371L1011S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0001.rowP371L1011S4O0 p w inside
  · subst k
    have same : P371L1011S5O0.box = b := Option.some.inj (sourceP371L1011S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0001.rowP371L1011S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0371Block0001
