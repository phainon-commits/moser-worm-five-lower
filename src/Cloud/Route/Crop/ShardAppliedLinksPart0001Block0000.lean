import Cloud.Route.Crop.AppliedLinksPart0001Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0001Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((1,1621,0,0),P1L1621S0O0.box),((1,1629,0,0),P1L1629S0O0.box),((1,1816,1,0),P1L1816S1O0.box),((1,1836,0,0),P1L1836S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP1L1621S0O0 : source (1,1621,0,0) = some P1L1621S0O0.box := rfl
theorem sourceP1L1629S0O0 : source (1,1629,0,0) = some P1L1629S0O0.box := rfl
theorem sourceP1L1816S1O0 : source (1,1816,1,0) = some P1L1816S1O0.box := rfl
theorem sourceP1L1836S0O0 : source (1,1836,0,0) = some P1L1836S0O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (1,1621,0,0) ∨ k = (1,1629,0,0) ∨ k = (1,1816,1,0) ∨ k = (1,1836,0,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0001.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3
  · subst k
    have same : P1L1621S0O0.box = b := Option.some.inj (sourceP1L1621S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0001Block0000.rowP1L1621S0O0 p w inside
  · subst k
    have same : P1L1629S0O0.box = b := Option.some.inj (sourceP1L1629S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0001Block0000.rowP1L1629S0O0 p w inside
  · subst k
    have same : P1L1816S1O0.box = b := Option.some.inj (sourceP1L1816S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0001Block0000.rowP1L1816S1O0 p w inside
  · subst k
    have same : P1L1836S0O0.box = b := Option.some.inj (sourceP1L1836S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0001Block0000.rowP1L1836S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0001Block0000
