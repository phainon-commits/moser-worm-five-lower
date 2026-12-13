import Cloud.Route.Crop.AppliedLinksPart0737Block0012
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0737Block0012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((737,2543,9,0),P737L2543S9O0.box),((737,2543,10,0),P737L2543S10O0.box),((737,2543,11,0),P737L2543S11O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP737L2543S9O0 : source (737,2543,9,0) = some P737L2543S9O0.box := rfl
theorem sourceP737L2543S10O0 : source (737,2543,10,0) = some P737L2543S10O0.box := rfl
theorem sourceP737L2543S11O0 : source (737,2543,11,0) = some P737L2543S11O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (737,2543,9,0) ∨ k = (737,2543,10,0) ∨ k = (737,2543,11,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0737.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2
  · subst k
    have same : P737L2543S9O0.box = b := Option.some.inj (sourceP737L2543S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0012.rowP737L2543S9O0 p w inside
  · subst k
    have same : P737L2543S10O0.box = b := Option.some.inj (sourceP737L2543S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0012.rowP737L2543S10O0 p w inside
  · subst k
    have same : P737L2543S11O0.box = b := Option.some.inj (sourceP737L2543S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0012.rowP737L2543S11O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0737Block0012
