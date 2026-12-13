import Cloud.Route.Crop.AppliedLinksPart0321Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0321Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((321,249,4,0),P321L249S4O0.box),((321,251,0,0),P321L251S0O0.box),((321,310,0,0),P321L310S0O0.box),((321,310,1,0),P321L310S1O0.box),((321,310,2,0),P321L310S2O0.box),((321,310,3,0),P321L310S3O0.box),((321,310,4,0),P321L310S4O0.box),((321,315,0,0),P321L315S0O0.box),((321,315,1,0),P321L315S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP321L249S4O0 : source (321,249,4,0) = some P321L249S4O0.box := rfl
theorem sourceP321L251S0O0 : source (321,251,0,0) = some P321L251S0O0.box := rfl
theorem sourceP321L310S0O0 : source (321,310,0,0) = some P321L310S0O0.box := rfl
theorem sourceP321L310S1O0 : source (321,310,1,0) = some P321L310S1O0.box := rfl
theorem sourceP321L310S2O0 : source (321,310,2,0) = some P321L310S2O0.box := rfl
theorem sourceP321L310S3O0 : source (321,310,3,0) = some P321L310S3O0.box := rfl
theorem sourceP321L310S4O0 : source (321,310,4,0) = some P321L310S4O0.box := rfl
theorem sourceP321L315S0O0 : source (321,315,0,0) = some P321L315S0O0.box := rfl
theorem sourceP321L315S1O0 : source (321,315,1,0) = some P321L315S1O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (321,249,4,0) ∨ k = (321,251,0,0) ∨ k = (321,310,0,0) ∨ k = (321,310,1,0) ∨ k = (321,310,2,0) ∨ k = (321,310,3,0) ∨ k = (321,310,4,0) ∨ k = (321,315,0,0) ∨ k = (321,315,1,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0321.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · subst k
    have same : P321L249S4O0.box = b := Option.some.inj (sourceP321L249S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0002.rowP321L249S4O0 p w inside
  · subst k
    have same : P321L251S0O0.box = b := Option.some.inj (sourceP321L251S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0002.rowP321L251S0O0 p w inside
  · subst k
    have same : P321L310S0O0.box = b := Option.some.inj (sourceP321L310S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0002.rowP321L310S0O0 p w inside
  · subst k
    have same : P321L310S1O0.box = b := Option.some.inj (sourceP321L310S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0002.rowP321L310S1O0 p w inside
  · subst k
    have same : P321L310S2O0.box = b := Option.some.inj (sourceP321L310S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0002.rowP321L310S2O0 p w inside
  · subst k
    have same : P321L310S3O0.box = b := Option.some.inj (sourceP321L310S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0002.rowP321L310S3O0 p w inside
  · subst k
    have same : P321L310S4O0.box = b := Option.some.inj (sourceP321L310S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0002.rowP321L310S4O0 p w inside
  · subst k
    have same : P321L315S0O0.box = b := Option.some.inj (sourceP321L315S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0002.rowP321L315S0O0 p w inside
  · subst k
    have same : P321L315S1O0.box = b := Option.some.inj (sourceP321L315S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0002.rowP321L315S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0321Block0002
