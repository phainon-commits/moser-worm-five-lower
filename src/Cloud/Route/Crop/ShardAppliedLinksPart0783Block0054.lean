import Cloud.Route.Crop.AppliedLinksPart0783Block0054
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0054
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,7177,15,0),P783L7177S15O0.box),((783,7177,16,0),P783L7177S16O0.box),((783,7177,25,0),P783L7177S25O0.box),((783,7177,26,0),P783L7177S26O0.box),((783,7177,27,0),P783L7177S27O0.box),((783,7177,28,0),P783L7177S28O0.box),((783,7177,29,0),P783L7177S29O0.box),((783,7177,30,0),P783L7177S30O0.box),((783,7177,32,0),P783L7177S32O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L7177S15O0 : source (783,7177,15,0) = some P783L7177S15O0.box := rfl
theorem sourceP783L7177S16O0 : source (783,7177,16,0) = some P783L7177S16O0.box := rfl
theorem sourceP783L7177S25O0 : source (783,7177,25,0) = some P783L7177S25O0.box := rfl
theorem sourceP783L7177S26O0 : source (783,7177,26,0) = some P783L7177S26O0.box := rfl
theorem sourceP783L7177S27O0 : source (783,7177,27,0) = some P783L7177S27O0.box := rfl
theorem sourceP783L7177S28O0 : source (783,7177,28,0) = some P783L7177S28O0.box := rfl
theorem sourceP783L7177S29O0 : source (783,7177,29,0) = some P783L7177S29O0.box := rfl
theorem sourceP783L7177S30O0 : source (783,7177,30,0) = some P783L7177S30O0.box := rfl
theorem sourceP783L7177S32O0 : source (783,7177,32,0) = some P783L7177S32O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,7177,15,0) ∨ k = (783,7177,16,0) ∨ k = (783,7177,25,0) ∨ k = (783,7177,26,0) ∨ k = (783,7177,27,0) ∨ k = (783,7177,28,0) ∨ k = (783,7177,29,0) ∨ k = (783,7177,30,0) ∨ k = (783,7177,32,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · subst k
    have same : P783L7177S15O0.box = b := Option.some.inj (sourceP783L7177S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0054.rowP783L7177S15O0 p w inside
  · subst k
    have same : P783L7177S16O0.box = b := Option.some.inj (sourceP783L7177S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0054.rowP783L7177S16O0 p w inside
  · subst k
    have same : P783L7177S25O0.box = b := Option.some.inj (sourceP783L7177S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0054.rowP783L7177S25O0 p w inside
  · subst k
    have same : P783L7177S26O0.box = b := Option.some.inj (sourceP783L7177S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0054.rowP783L7177S26O0 p w inside
  · subst k
    have same : P783L7177S27O0.box = b := Option.some.inj (sourceP783L7177S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0054.rowP783L7177S27O0 p w inside
  · subst k
    have same : P783L7177S28O0.box = b := Option.some.inj (sourceP783L7177S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0054.rowP783L7177S28O0 p w inside
  · subst k
    have same : P783L7177S29O0.box = b := Option.some.inj (sourceP783L7177S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0054.rowP783L7177S29O0 p w inside
  · subst k
    have same : P783L7177S30O0.box = b := Option.some.inj (sourceP783L7177S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0054.rowP783L7177S30O0 p w inside
  · subst k
    have same : P783L7177S32O0.box = b := Option.some.inj (sourceP783L7177S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0054.rowP783L7177S32O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0054
