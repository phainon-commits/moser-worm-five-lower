import Cloud.Route.Crop.AppliedLinksPart0337Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0337Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((337,38,13,0),P337L38S13O0.box),((337,38,14,0),P337L38S14O0.box),((337,38,15,0),P337L38S15O0.box),((337,38,16,0),P337L38S16O0.box),((337,38,17,0),P337L38S17O0.box),((337,65,0,0),P337L65S0O0.box),((337,164,1,0),P337L164S1O0.box),((337,164,2,0),P337L164S2O0.box),((337,164,3,0),P337L164S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP337L38S13O0 : source (337,38,13,0) = some P337L38S13O0.box := rfl
theorem sourceP337L38S14O0 : source (337,38,14,0) = some P337L38S14O0.box := rfl
theorem sourceP337L38S15O0 : source (337,38,15,0) = some P337L38S15O0.box := rfl
theorem sourceP337L38S16O0 : source (337,38,16,0) = some P337L38S16O0.box := rfl
theorem sourceP337L38S17O0 : source (337,38,17,0) = some P337L38S17O0.box := rfl
theorem sourceP337L65S0O0 : source (337,65,0,0) = some P337L65S0O0.box := rfl
theorem sourceP337L164S1O0 : source (337,164,1,0) = some P337L164S1O0.box := rfl
theorem sourceP337L164S2O0 : source (337,164,2,0) = some P337L164S2O0.box := rfl
theorem sourceP337L164S3O0 : source (337,164,3,0) = some P337L164S3O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (337,38,13,0) ∨ k = (337,38,14,0) ∨ k = (337,38,15,0) ∨ k = (337,38,16,0) ∨ k = (337,38,17,0) ∨ k = (337,65,0,0) ∨ k = (337,164,1,0) ∨ k = (337,164,2,0) ∨ k = (337,164,3,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0337.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · subst k
    have same : P337L38S13O0.box = b := Option.some.inj (sourceP337L38S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0337Block0002.rowP337L38S13O0 p w inside
  · subst k
    have same : P337L38S14O0.box = b := Option.some.inj (sourceP337L38S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0337Block0002.rowP337L38S14O0 p w inside
  · subst k
    have same : P337L38S15O0.box = b := Option.some.inj (sourceP337L38S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0337Block0002.rowP337L38S15O0 p w inside
  · subst k
    have same : P337L38S16O0.box = b := Option.some.inj (sourceP337L38S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0337Block0002.rowP337L38S16O0 p w inside
  · subst k
    have same : P337L38S17O0.box = b := Option.some.inj (sourceP337L38S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0337Block0002.rowP337L38S17O0 p w inside
  · subst k
    have same : P337L65S0O0.box = b := Option.some.inj (sourceP337L65S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0337Block0002.rowP337L65S0O0 p w inside
  · subst k
    have same : P337L164S1O0.box = b := Option.some.inj (sourceP337L164S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0337Block0002.rowP337L164S1O0 p w inside
  · subst k
    have same : P337L164S2O0.box = b := Option.some.inj (sourceP337L164S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0337Block0002.rowP337L164S2O0 p w inside
  · subst k
    have same : P337L164S3O0.box = b := Option.some.inj (sourceP337L164S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0337Block0002.rowP337L164S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0337Block0002
