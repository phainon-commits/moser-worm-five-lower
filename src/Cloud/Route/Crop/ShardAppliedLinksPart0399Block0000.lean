import Cloud.Route.Crop.AppliedLinksPart0399Block0000
import Cloud.Route.SparseInteger
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0399Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((399,603,0,0),P399L603S0O0.box),((399,603,1,0),P399L603S1O0.box),((399,603,2,0),P399L603S2O0.box),((399,603,3,0),P399L603S3O0.box),((399,603,4,0),P399L603S4O0.box),((399,603,5,0),P399L603S5O0.box),((399,603,6,0),P399L603S6O0.box),((399,603,7,0),P399L603S7O0.box),((399,603,8,0),P399L603S8O0.box),((399,603,9,0),P399L603S9O0.box),((399,603,10,0),P399L603S10O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP399L603S0O0 : source (399,603,0,0) = some P399L603S0O0.box := rfl
theorem sourceP399L603S1O0 : source (399,603,1,0) = some P399L603S1O0.box := rfl
theorem sourceP399L603S2O0 : source (399,603,2,0) = some P399L603S2O0.box := rfl
theorem sourceP399L603S3O0 : source (399,603,3,0) = some P399L603S3O0.box := rfl
theorem sourceP399L603S4O0 : source (399,603,4,0) = some P399L603S4O0.box := rfl
theorem sourceP399L603S5O0 : source (399,603,5,0) = some P399L603S5O0.box := rfl
theorem sourceP399L603S6O0 : source (399,603,6,0) = some P399L603S6O0.box := rfl
theorem sourceP399L603S7O0 : source (399,603,7,0) = some P399L603S7O0.box := rfl
theorem sourceP399L603S8O0 : source (399,603,8,0) = some P399L603S8O0.box := rfl
theorem sourceP399L603S9O0 : source (399,603,9,0) = some P399L603S9O0.box := rfl
theorem sourceP399L603S10O0 : source (399,603,10,0) = some P399L603S10O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (399,603,0,0) ∨ k = (399,603,1,0) ∨ k = (399,603,2,0) ∨ k = (399,603,3,0) ∨ k = (399,603,4,0) ∨ k = (399,603,5,0) ∨ k = (399,603,6,0) ∨ k = (399,603,7,0) ∨ k = (399,603,8,0) ∨ k = (399,603,9,0) ∨ k = (399,603,10,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0399.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · subst k
    have same : P399L603S0O0.box = b := Option.some.inj (sourceP399L603S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0399Block0000.rowP399L603S0O0 p w inside
  · subst k
    have same : P399L603S1O0.box = b := Option.some.inj (sourceP399L603S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0399Block0000.rowP399L603S1O0 p w inside
  · subst k
    have same : P399L603S2O0.box = b := Option.some.inj (sourceP399L603S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0399Block0000.rowP399L603S2O0 p w inside
  · subst k
    have same : P399L603S3O0.box = b := Option.some.inj (sourceP399L603S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0399Block0000.rowP399L603S3O0 p w inside
  · subst k
    have same : P399L603S4O0.box = b := Option.some.inj (sourceP399L603S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0399Block0000.rowP399L603S4O0 p w inside
  · subst k
    have same : P399L603S5O0.box = b := Option.some.inj (sourceP399L603S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0399Block0000.rowP399L603S5O0 p w inside
  · subst k
    have same : P399L603S6O0.box = b := Option.some.inj (sourceP399L603S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0399Block0000.rowP399L603S6O0 p w inside
  · subst k
    have same : P399L603S7O0.box = b := Option.some.inj (sourceP399L603S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0399Block0000.rowP399L603S7O0 p w inside
  · subst k
    have same : P399L603S8O0.box = b := Option.some.inj (sourceP399L603S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0399Block0000.rowP399L603S8O0 p w inside
  · subst k
    have same : P399L603S9O0.box = b := Option.some.inj (sourceP399L603S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0399Block0000.rowP399L603S9O0 p w inside
  · subst k
    have same : P399L603S10O0.box = b := Option.some.inj (sourceP399L603S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0399Block0000.rowP399L603S10O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0399Block0000
