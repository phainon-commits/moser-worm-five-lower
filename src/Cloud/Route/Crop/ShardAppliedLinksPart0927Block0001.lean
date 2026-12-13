import Cloud.Route.Crop.AppliedLinksPart0927Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0927Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((927,179,5,0),P927L179S5O0.box),((927,179,6,0),P927L179S6O0.box),((927,179,12,0),P927L179S12O0.box),((927,179,13,0),P927L179S13O0.box),((927,179,14,0),P927L179S14O0.box),((927,179,16,0),P927L179S16O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP927L179S5O0 : source (927,179,5,0) = some P927L179S5O0.box := rfl
theorem sourceP927L179S6O0 : source (927,179,6,0) = some P927L179S6O0.box := rfl
theorem sourceP927L179S12O0 : source (927,179,12,0) = some P927L179S12O0.box := rfl
theorem sourceP927L179S13O0 : source (927,179,13,0) = some P927L179S13O0.box := rfl
theorem sourceP927L179S14O0 : source (927,179,14,0) = some P927L179S14O0.box := rfl
theorem sourceP927L179S16O0 : source (927,179,16,0) = some P927L179S16O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (927,179,5,0) ∨ k = (927,179,6,0) ∨ k = (927,179,12,0) ∨ k = (927,179,13,0) ∨ k = (927,179,14,0) ∨ k = (927,179,16,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0927.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5
  · subst k
    have same : P927L179S5O0.box = b := Option.some.inj (sourceP927L179S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0927Block0001.rowP927L179S5O0 p w inside
  · subst k
    have same : P927L179S6O0.box = b := Option.some.inj (sourceP927L179S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0927Block0001.rowP927L179S6O0 p w inside
  · subst k
    have same : P927L179S12O0.box = b := Option.some.inj (sourceP927L179S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0927Block0001.rowP927L179S12O0 p w inside
  · subst k
    have same : P927L179S13O0.box = b := Option.some.inj (sourceP927L179S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0927Block0001.rowP927L179S13O0 p w inside
  · subst k
    have same : P927L179S14O0.box = b := Option.some.inj (sourceP927L179S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0927Block0001.rowP927L179S14O0 p w inside
  · subst k
    have same : P927L179S16O0.box = b := Option.some.inj (sourceP927L179S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0927Block0001.rowP927L179S16O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0927Block0001
