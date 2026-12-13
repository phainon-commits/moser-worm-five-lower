import Cloud.Route.Crop.AppliedLinksPart0527Block0064
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0064
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,6060,4,0),P527L6060S4O0.box),((527,6060,5,0),P527L6060S5O0.box),((527,6060,6,0),P527L6060S6O0.box),((527,6060,7,0),P527L6060S7O0.box),((527,6060,8,0),P527L6060S8O0.box),((527,6060,9,0),P527L6060S9O0.box),((527,6091,4,0),P527L6091S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L6060S4O0 : source (527,6060,4,0) = some P527L6060S4O0.box := rfl
theorem sourceP527L6060S5O0 : source (527,6060,5,0) = some P527L6060S5O0.box := rfl
theorem sourceP527L6060S6O0 : source (527,6060,6,0) = some P527L6060S6O0.box := rfl
theorem sourceP527L6060S7O0 : source (527,6060,7,0) = some P527L6060S7O0.box := rfl
theorem sourceP527L6060S8O0 : source (527,6060,8,0) = some P527L6060S8O0.box := rfl
theorem sourceP527L6060S9O0 : source (527,6060,9,0) = some P527L6060S9O0.box := rfl
theorem sourceP527L6091S4O0 : source (527,6091,4,0) = some P527L6091S4O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,6060,4,0) ∨ k = (527,6060,5,0) ∨ k = (527,6060,6,0) ∨ k = (527,6060,7,0) ∨ k = (527,6060,8,0) ∨ k = (527,6060,9,0) ∨ k = (527,6091,4,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · subst k
    have same : P527L6060S4O0.box = b := Option.some.inj (sourceP527L6060S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0064.rowP527L6060S4O0 p w inside
  · subst k
    have same : P527L6060S5O0.box = b := Option.some.inj (sourceP527L6060S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0064.rowP527L6060S5O0 p w inside
  · subst k
    have same : P527L6060S6O0.box = b := Option.some.inj (sourceP527L6060S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0064.rowP527L6060S6O0 p w inside
  · subst k
    have same : P527L6060S7O0.box = b := Option.some.inj (sourceP527L6060S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0064.rowP527L6060S7O0 p w inside
  · subst k
    have same : P527L6060S8O0.box = b := Option.some.inj (sourceP527L6060S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0064.rowP527L6060S8O0 p w inside
  · subst k
    have same : P527L6060S9O0.box = b := Option.some.inj (sourceP527L6060S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0064.rowP527L6060S9O0 p w inside
  · subst k
    have same : P527L6091S4O0.box = b := Option.some.inj (sourceP527L6091S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0064.rowP527L6091S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0064
