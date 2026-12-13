import Cloud.Route.Crop.AppliedLinksPart0523Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0523Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((523,365,2,0),P523L365S2O0.box),((523,367,3,0),P523L367S3O0.box),((523,367,4,0),P523L367S4O0.box),((523,367,5,0),P523L367S5O0.box),((523,367,8,0),P523L367S8O0.box),((523,367,9,0),P523L367S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP523L365S2O0 : source (523,365,2,0) = some P523L365S2O0.box := rfl
theorem sourceP523L367S3O0 : source (523,367,3,0) = some P523L367S3O0.box := rfl
theorem sourceP523L367S4O0 : source (523,367,4,0) = some P523L367S4O0.box := rfl
theorem sourceP523L367S5O0 : source (523,367,5,0) = some P523L367S5O0.box := rfl
theorem sourceP523L367S8O0 : source (523,367,8,0) = some P523L367S8O0.box := rfl
theorem sourceP523L367S9O0 : source (523,367,9,0) = some P523L367S9O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (523,365,2,0) ∨ k = (523,367,3,0) ∨ k = (523,367,4,0) ∨ k = (523,367,5,0) ∨ k = (523,367,8,0) ∨ k = (523,367,9,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0523.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5
  · subst k
    have same : P523L365S2O0.box = b := Option.some.inj (sourceP523L365S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0002.rowP523L365S2O0 p w inside
  · subst k
    have same : P523L367S3O0.box = b := Option.some.inj (sourceP523L367S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0002.rowP523L367S3O0 p w inside
  · subst k
    have same : P523L367S4O0.box = b := Option.some.inj (sourceP523L367S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0002.rowP523L367S4O0 p w inside
  · subst k
    have same : P523L367S5O0.box = b := Option.some.inj (sourceP523L367S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0002.rowP523L367S5O0 p w inside
  · subst k
    have same : P523L367S8O0.box = b := Option.some.inj (sourceP523L367S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0002.rowP523L367S8O0 p w inside
  · subst k
    have same : P523L367S9O0.box = b := Option.some.inj (sourceP523L367S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0002.rowP523L367S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0523Block0002
