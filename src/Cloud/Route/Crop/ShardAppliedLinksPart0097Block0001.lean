import Cloud.Route.Crop.AppliedLinksPart0097Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0097Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((97,220,1,0),P97L220S1O0.box),((97,220,3,0),P97L220S3O0.box),((97,442,0,0),P97L442S0O0.box),((97,442,2,0),P97L442S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP97L220S1O0 : source (97,220,1,0) = some P97L220S1O0.box := rfl
theorem sourceP97L220S3O0 : source (97,220,3,0) = some P97L220S3O0.box := rfl
theorem sourceP97L442S0O0 : source (97,442,0,0) = some P97L442S0O0.box := rfl
theorem sourceP97L442S2O0 : source (97,442,2,0) = some P97L442S2O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (97,220,1,0) ∨ k = (97,220,3,0) ∨ k = (97,442,0,0) ∨ k = (97,442,2,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0097.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3
  · subst k
    have same : P97L220S1O0.box = b := Option.some.inj (sourceP97L220S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0097Block0001.rowP97L220S1O0 p w inside
  · subst k
    have same : P97L220S3O0.box = b := Option.some.inj (sourceP97L220S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0097Block0001.rowP97L220S3O0 p w inside
  · subst k
    have same : P97L442S0O0.box = b := Option.some.inj (sourceP97L442S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0097Block0001.rowP97L442S0O0 p w inside
  · subst k
    have same : P97L442S2O0.box = b := Option.some.inj (sourceP97L442S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0097Block0001.rowP97L442S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0097Block0001
