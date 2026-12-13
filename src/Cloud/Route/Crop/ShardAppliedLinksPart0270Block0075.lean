import Cloud.Route.Crop.AppliedLinksPart0270Block0075
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0075
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,27520,6,0),P270L27520S6O0.box),((270,27520,7,0),P270L27520S7O0.box),((270,27520,8,0),P270L27520S8O0.box),((270,27520,9,0),P270L27520S9O0.box),((270,27520,11,0),P270L27520S11O0.box),((270,27520,14,0),P270L27520S14O0.box),((270,27520,15,0),P270L27520S15O0.box),((270,27520,17,0),P270L27520S17O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L27520S6O0 : source (270,27520,6,0) = some P270L27520S6O0.box := rfl
theorem sourceP270L27520S7O0 : source (270,27520,7,0) = some P270L27520S7O0.box := rfl
theorem sourceP270L27520S8O0 : source (270,27520,8,0) = some P270L27520S8O0.box := rfl
theorem sourceP270L27520S9O0 : source (270,27520,9,0) = some P270L27520S9O0.box := rfl
theorem sourceP270L27520S11O0 : source (270,27520,11,0) = some P270L27520S11O0.box := rfl
theorem sourceP270L27520S14O0 : source (270,27520,14,0) = some P270L27520S14O0.box := rfl
theorem sourceP270L27520S15O0 : source (270,27520,15,0) = some P270L27520S15O0.box := rfl
theorem sourceP270L27520S17O0 : source (270,27520,17,0) = some P270L27520S17O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,27520,6,0) ∨ k = (270,27520,7,0) ∨ k = (270,27520,8,0) ∨ k = (270,27520,9,0) ∨ k = (270,27520,11,0) ∨ k = (270,27520,14,0) ∨ k = (270,27520,15,0) ∨ k = (270,27520,17,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · subst k
    have same : P270L27520S6O0.box = b := Option.some.inj (sourceP270L27520S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0075.rowP270L27520S6O0 p w inside
  · subst k
    have same : P270L27520S7O0.box = b := Option.some.inj (sourceP270L27520S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0075.rowP270L27520S7O0 p w inside
  · subst k
    have same : P270L27520S8O0.box = b := Option.some.inj (sourceP270L27520S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0075.rowP270L27520S8O0 p w inside
  · subst k
    have same : P270L27520S9O0.box = b := Option.some.inj (sourceP270L27520S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0075.rowP270L27520S9O0 p w inside
  · subst k
    have same : P270L27520S11O0.box = b := Option.some.inj (sourceP270L27520S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0075.rowP270L27520S11O0 p w inside
  · subst k
    have same : P270L27520S14O0.box = b := Option.some.inj (sourceP270L27520S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0075.rowP270L27520S14O0 p w inside
  · subst k
    have same : P270L27520S15O0.box = b := Option.some.inj (sourceP270L27520S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0075.rowP270L27520S15O0 p w inside
  · subst k
    have same : P270L27520S17O0.box = b := Option.some.inj (sourceP270L27520S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0075.rowP270L27520S17O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0075
