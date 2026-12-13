import Cloud.Route.Crop.AppliedLinksPart0896Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0896Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((896,722,0,0),P896L722S0O0.box),((896,780,0,0),P896L780S0O0.box),((896,1025,1,0),P896L1025S1O0.box),((896,2373,2,0),P896L2373S2O0.box),((896,2814,3,0),P896L2814S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP896L722S0O0 : source (896,722,0,0) = some P896L722S0O0.box := rfl
theorem sourceP896L780S0O0 : source (896,780,0,0) = some P896L780S0O0.box := rfl
theorem sourceP896L1025S1O0 : source (896,1025,1,0) = some P896L1025S1O0.box := rfl
theorem sourceP896L2373S2O0 : source (896,2373,2,0) = some P896L2373S2O0.box := rfl
theorem sourceP896L2814S3O0 : source (896,2814,3,0) = some P896L2814S3O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (896,722,0,0) ∨ k = (896,780,0,0) ∨ k = (896,1025,1,0) ∨ k = (896,2373,2,0) ∨ k = (896,2814,3,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0896.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4
  · subst k
    have same : P896L722S0O0.box = b := Option.some.inj (sourceP896L722S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0896Block0000.rowP896L722S0O0 p w inside
  · subst k
    have same : P896L780S0O0.box = b := Option.some.inj (sourceP896L780S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0896Block0000.rowP896L780S0O0 p w inside
  · subst k
    have same : P896L1025S1O0.box = b := Option.some.inj (sourceP896L1025S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0896Block0000.rowP896L1025S1O0 p w inside
  · subst k
    have same : P896L2373S2O0.box = b := Option.some.inj (sourceP896L2373S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0896Block0000.rowP896L2373S2O0 p w inside
  · subst k
    have same : P896L2814S3O0.box = b := Option.some.inj (sourceP896L2814S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0896Block0000.rowP896L2814S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0896Block0000
