import Cloud.Route.Crop.AppliedLinksPart0480Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0480Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((480,52,7,0),P480L52S7O0.box),((480,52,12,0),P480L52S12O0.box),((480,52,13,0),P480L52S13O0.box),((480,52,16,0),P480L52S16O0.box),((480,292,0,0),P480L292S0O0.box),((480,292,1,0),P480L292S1O0.box),((480,292,2,0),P480L292S2O0.box),((480,292,3,0),P480L292S3O0.box),((480,292,4,0),P480L292S4O0.box),((480,292,5,0),P480L292S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP480L52S7O0 : source (480,52,7,0) = some P480L52S7O0.box := rfl
theorem sourceP480L52S12O0 : source (480,52,12,0) = some P480L52S12O0.box := rfl
theorem sourceP480L52S13O0 : source (480,52,13,0) = some P480L52S13O0.box := rfl
theorem sourceP480L52S16O0 : source (480,52,16,0) = some P480L52S16O0.box := rfl
theorem sourceP480L292S0O0 : source (480,292,0,0) = some P480L292S0O0.box := rfl
theorem sourceP480L292S1O0 : source (480,292,1,0) = some P480L292S1O0.box := rfl
theorem sourceP480L292S2O0 : source (480,292,2,0) = some P480L292S2O0.box := rfl
theorem sourceP480L292S3O0 : source (480,292,3,0) = some P480L292S3O0.box := rfl
theorem sourceP480L292S4O0 : source (480,292,4,0) = some P480L292S4O0.box := rfl
theorem sourceP480L292S5O0 : source (480,292,5,0) = some P480L292S5O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (480,52,7,0) ∨ k = (480,52,12,0) ∨ k = (480,52,13,0) ∨ k = (480,52,16,0) ∨ k = (480,292,0,0) ∨ k = (480,292,1,0) ∨ k = (480,292,2,0) ∨ k = (480,292,3,0) ∨ k = (480,292,4,0) ∨ k = (480,292,5,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0480.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · subst k
    have same : P480L52S7O0.box = b := Option.some.inj (sourceP480L52S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0001.rowP480L52S7O0 p w inside
  · subst k
    have same : P480L52S12O0.box = b := Option.some.inj (sourceP480L52S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0001.rowP480L52S12O0 p w inside
  · subst k
    have same : P480L52S13O0.box = b := Option.some.inj (sourceP480L52S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0001.rowP480L52S13O0 p w inside
  · subst k
    have same : P480L52S16O0.box = b := Option.some.inj (sourceP480L52S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0001.rowP480L52S16O0 p w inside
  · subst k
    have same : P480L292S0O0.box = b := Option.some.inj (sourceP480L292S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0001.rowP480L292S0O0 p w inside
  · subst k
    have same : P480L292S1O0.box = b := Option.some.inj (sourceP480L292S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0001.rowP480L292S1O0 p w inside
  · subst k
    have same : P480L292S2O0.box = b := Option.some.inj (sourceP480L292S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0001.rowP480L292S2O0 p w inside
  · subst k
    have same : P480L292S3O0.box = b := Option.some.inj (sourceP480L292S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0001.rowP480L292S3O0 p w inside
  · subst k
    have same : P480L292S4O0.box = b := Option.some.inj (sourceP480L292S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0001.rowP480L292S4O0 p w inside
  · subst k
    have same : P480L292S5O0.box = b := Option.some.inj (sourceP480L292S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0001.rowP480L292S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0480Block0001
