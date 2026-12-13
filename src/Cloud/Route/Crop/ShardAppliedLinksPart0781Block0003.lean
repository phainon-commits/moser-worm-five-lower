import Cloud.Route.Crop.AppliedLinksPart0781Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0781Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((781,822,1,0),P781L822S1O0.box),((781,822,4,0),P781L822S4O0.box),((781,822,5,0),P781L822S5O0.box),((781,822,6,0),P781L822S6O0.box),((781,822,7,0),P781L822S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP781L822S1O0 : source (781,822,1,0) = some P781L822S1O0.box := rfl
theorem sourceP781L822S4O0 : source (781,822,4,0) = some P781L822S4O0.box := rfl
theorem sourceP781L822S5O0 : source (781,822,5,0) = some P781L822S5O0.box := rfl
theorem sourceP781L822S6O0 : source (781,822,6,0) = some P781L822S6O0.box := rfl
theorem sourceP781L822S7O0 : source (781,822,7,0) = some P781L822S7O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (781,822,1,0) ∨ k = (781,822,4,0) ∨ k = (781,822,5,0) ∨ k = (781,822,6,0) ∨ k = (781,822,7,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0781.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4
  · subst k
    have same : P781L822S1O0.box = b := Option.some.inj (sourceP781L822S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0003.rowP781L822S1O0 p w inside
  · subst k
    have same : P781L822S4O0.box = b := Option.some.inj (sourceP781L822S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0003.rowP781L822S4O0 p w inside
  · subst k
    have same : P781L822S5O0.box = b := Option.some.inj (sourceP781L822S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0003.rowP781L822S5O0 p w inside
  · subst k
    have same : P781L822S6O0.box = b := Option.some.inj (sourceP781L822S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0003.rowP781L822S6O0 p w inside
  · subst k
    have same : P781L822S7O0.box = b := Option.some.inj (sourceP781L822S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0003.rowP781L822S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0781Block0003
