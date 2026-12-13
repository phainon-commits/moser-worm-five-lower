import Cloud.Route.Crop.AppliedLinksPart0525Block0008
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0525Block0008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((525,2105,0,0),P525L2105S0O0.box),((525,2105,1,0),P525L2105S1O0.box),((525,2120,0,0),P525L2120S0O0.box),((525,2120,1,0),P525L2120S1O0.box),((525,2120,2,0),P525L2120S2O0.box),((525,2120,3,0),P525L2120S3O0.box),((525,2120,4,0),P525L2120S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP525L2105S0O0 : source (525,2105,0,0) = some P525L2105S0O0.box := rfl
theorem sourceP525L2105S1O0 : source (525,2105,1,0) = some P525L2105S1O0.box := rfl
theorem sourceP525L2120S0O0 : source (525,2120,0,0) = some P525L2120S0O0.box := rfl
theorem sourceP525L2120S1O0 : source (525,2120,1,0) = some P525L2120S1O0.box := rfl
theorem sourceP525L2120S2O0 : source (525,2120,2,0) = some P525L2120S2O0.box := rfl
theorem sourceP525L2120S3O0 : source (525,2120,3,0) = some P525L2120S3O0.box := rfl
theorem sourceP525L2120S4O0 : source (525,2120,4,0) = some P525L2120S4O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (525,2105,0,0) ∨ k = (525,2105,1,0) ∨ k = (525,2120,0,0) ∨ k = (525,2120,1,0) ∨ k = (525,2120,2,0) ∨ k = (525,2120,3,0) ∨ k = (525,2120,4,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0525.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · subst k
    have same : P525L2105S0O0.box = b := Option.some.inj (sourceP525L2105S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0008.rowP525L2105S0O0 p w inside
  · subst k
    have same : P525L2105S1O0.box = b := Option.some.inj (sourceP525L2105S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0008.rowP525L2105S1O0 p w inside
  · subst k
    have same : P525L2120S0O0.box = b := Option.some.inj (sourceP525L2120S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0008.rowP525L2120S0O0 p w inside
  · subst k
    have same : P525L2120S1O0.box = b := Option.some.inj (sourceP525L2120S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0008.rowP525L2120S1O0 p w inside
  · subst k
    have same : P525L2120S2O0.box = b := Option.some.inj (sourceP525L2120S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0008.rowP525L2120S2O0 p w inside
  · subst k
    have same : P525L2120S3O0.box = b := Option.some.inj (sourceP525L2120S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0008.rowP525L2120S3O0 p w inside
  · subst k
    have same : P525L2120S4O0.box = b := Option.some.inj (sourceP525L2120S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0008.rowP525L2120S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0525Block0008
