import Cloud.Route.Crop.AppliedLinksPart0535Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0535Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((535,62,0,0),P535L62S0O0.box),((535,62,3,0),P535L62S3O0.box),((535,62,4,0),P535L62S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP535L62S0O0 : source (535,62,0,0) = some P535L62S0O0.box := rfl
theorem sourceP535L62S3O0 : source (535,62,3,0) = some P535L62S3O0.box := rfl
theorem sourceP535L62S4O0 : source (535,62,4,0) = some P535L62S4O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (535,62,0,0) ∨ k = (535,62,3,0) ∨ k = (535,62,4,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0535.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2
  · subst k
    have same : P535L62S0O0.box = b := Option.some.inj (sourceP535L62S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0535Block0000.rowP535L62S0O0 p w inside
  · subst k
    have same : P535L62S3O0.box = b := Option.some.inj (sourceP535L62S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0535Block0000.rowP535L62S3O0 p w inside
  · subst k
    have same : P535L62S4O0.box = b := Option.some.inj (sourceP535L62S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0535Block0000.rowP535L62S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0535Block0000
