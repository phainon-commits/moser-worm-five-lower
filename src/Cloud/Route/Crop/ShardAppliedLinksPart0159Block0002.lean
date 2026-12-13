import Cloud.Route.Crop.AppliedLinksPart0159Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0159Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((159,738,23,0),P159L738S23O0.box),((159,738,25,0),P159L738S25O0.box),((159,738,26,0),P159L738S26O0.box),((159,974,1,0),P159L974S1O0.box),((159,974,2,0),P159L974S2O0.box),((159,974,3,0),P159L974S3O0.box),((159,974,5,0),P159L974S5O0.box),((159,974,6,0),P159L974S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP159L738S23O0 : source (159,738,23,0) = some P159L738S23O0.box := rfl
theorem sourceP159L738S25O0 : source (159,738,25,0) = some P159L738S25O0.box := rfl
theorem sourceP159L738S26O0 : source (159,738,26,0) = some P159L738S26O0.box := rfl
theorem sourceP159L974S1O0 : source (159,974,1,0) = some P159L974S1O0.box := rfl
theorem sourceP159L974S2O0 : source (159,974,2,0) = some P159L974S2O0.box := rfl
theorem sourceP159L974S3O0 : source (159,974,3,0) = some P159L974S3O0.box := rfl
theorem sourceP159L974S5O0 : source (159,974,5,0) = some P159L974S5O0.box := rfl
theorem sourceP159L974S6O0 : source (159,974,6,0) = some P159L974S6O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (159,738,23,0) ∨ k = (159,738,25,0) ∨ k = (159,738,26,0) ∨ k = (159,974,1,0) ∨ k = (159,974,2,0) ∨ k = (159,974,3,0) ∨ k = (159,974,5,0) ∨ k = (159,974,6,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0159.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · subst k
    have same : P159L738S23O0.box = b := Option.some.inj (sourceP159L738S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0002.rowP159L738S23O0 p w inside
  · subst k
    have same : P159L738S25O0.box = b := Option.some.inj (sourceP159L738S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0002.rowP159L738S25O0 p w inside
  · subst k
    have same : P159L738S26O0.box = b := Option.some.inj (sourceP159L738S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0002.rowP159L738S26O0 p w inside
  · subst k
    have same : P159L974S1O0.box = b := Option.some.inj (sourceP159L974S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0002.rowP159L974S1O0 p w inside
  · subst k
    have same : P159L974S2O0.box = b := Option.some.inj (sourceP159L974S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0002.rowP159L974S2O0 p w inside
  · subst k
    have same : P159L974S3O0.box = b := Option.some.inj (sourceP159L974S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0002.rowP159L974S3O0 p w inside
  · subst k
    have same : P159L974S5O0.box = b := Option.some.inj (sourceP159L974S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0002.rowP159L974S5O0 p w inside
  · subst k
    have same : P159L974S6O0.box = b := Option.some.inj (sourceP159L974S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0002.rowP159L974S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0159Block0002
