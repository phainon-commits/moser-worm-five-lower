import Cloud.Route.Crop.AppliedLinksPart0866Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0866Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((866,140,1,0),P866L140S1O0.box),((866,414,6,0),P866L414S6O0.box),((866,527,0,0),P866L527S0O0.box),((866,538,4,0),P866L538S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP866L140S1O0 : source (866,140,1,0) = some P866L140S1O0.box := rfl
theorem sourceP866L414S6O0 : source (866,414,6,0) = some P866L414S6O0.box := rfl
theorem sourceP866L527S0O0 : source (866,527,0,0) = some P866L527S0O0.box := rfl
theorem sourceP866L538S4O0 : source (866,538,4,0) = some P866L538S4O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (866,140,1,0) ∨ k = (866,414,6,0) ∨ k = (866,527,0,0) ∨ k = (866,538,4,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0866.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3
  · subst k
    have same : P866L140S1O0.box = b := Option.some.inj (sourceP866L140S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0866Block0000.rowP866L140S1O0 p w inside
  · subst k
    have same : P866L414S6O0.box = b := Option.some.inj (sourceP866L414S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0866Block0000.rowP866L414S6O0 p w inside
  · subst k
    have same : P866L527S0O0.box = b := Option.some.inj (sourceP866L527S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0866Block0000.rowP866L527S0O0 p w inside
  · subst k
    have same : P866L538S4O0.box = b := Option.some.inj (sourceP866L538S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0866Block0000.rowP866L538S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0866Block0000
