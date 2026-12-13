import Cloud.Route.Crop.AppliedLinksPart0960Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0960Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((960,51,0,0),P960L51S0O0.box),((960,51,1,0),P960L51S1O0.box),((960,51,2,0),P960L51S2O0.box),((960,51,3,0),P960L51S3O0.box),((960,51,4,0),P960L51S4O0.box),((960,51,5,0),P960L51S5O0.box),((960,51,6,0),P960L51S6O0.box),((960,51,7,0),P960L51S7O0.box),((960,214,0,0),P960L214S0O0.box),((960,214,1,0),P960L214S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP960L51S0O0 : source (960,51,0,0) = some P960L51S0O0.box := rfl
theorem sourceP960L51S1O0 : source (960,51,1,0) = some P960L51S1O0.box := rfl
theorem sourceP960L51S2O0 : source (960,51,2,0) = some P960L51S2O0.box := rfl
theorem sourceP960L51S3O0 : source (960,51,3,0) = some P960L51S3O0.box := rfl
theorem sourceP960L51S4O0 : source (960,51,4,0) = some P960L51S4O0.box := rfl
theorem sourceP960L51S5O0 : source (960,51,5,0) = some P960L51S5O0.box := rfl
theorem sourceP960L51S6O0 : source (960,51,6,0) = some P960L51S6O0.box := rfl
theorem sourceP960L51S7O0 : source (960,51,7,0) = some P960L51S7O0.box := rfl
theorem sourceP960L214S0O0 : source (960,214,0,0) = some P960L214S0O0.box := rfl
theorem sourceP960L214S1O0 : source (960,214,1,0) = some P960L214S1O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (960,51,0,0) ∨ k = (960,51,1,0) ∨ k = (960,51,2,0) ∨ k = (960,51,3,0) ∨ k = (960,51,4,0) ∨ k = (960,51,5,0) ∨ k = (960,51,6,0) ∨ k = (960,51,7,0) ∨ k = (960,214,0,0) ∨ k = (960,214,1,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0960.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · subst k
    have same : P960L51S0O0.box = b := Option.some.inj (sourceP960L51S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0960Block0000.rowP960L51S0O0 p w inside
  · subst k
    have same : P960L51S1O0.box = b := Option.some.inj (sourceP960L51S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0960Block0000.rowP960L51S1O0 p w inside
  · subst k
    have same : P960L51S2O0.box = b := Option.some.inj (sourceP960L51S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0960Block0000.rowP960L51S2O0 p w inside
  · subst k
    have same : P960L51S3O0.box = b := Option.some.inj (sourceP960L51S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0960Block0000.rowP960L51S3O0 p w inside
  · subst k
    have same : P960L51S4O0.box = b := Option.some.inj (sourceP960L51S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0960Block0000.rowP960L51S4O0 p w inside
  · subst k
    have same : P960L51S5O0.box = b := Option.some.inj (sourceP960L51S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0960Block0000.rowP960L51S5O0 p w inside
  · subst k
    have same : P960L51S6O0.box = b := Option.some.inj (sourceP960L51S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0960Block0000.rowP960L51S6O0 p w inside
  · subst k
    have same : P960L51S7O0.box = b := Option.some.inj (sourceP960L51S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0960Block0000.rowP960L51S7O0 p w inside
  · subst k
    have same : P960L214S0O0.box = b := Option.some.inj (sourceP960L214S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0960Block0000.rowP960L214S0O0 p w inside
  · subst k
    have same : P960L214S1O0.box = b := Option.some.inj (sourceP960L214S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0960Block0000.rowP960L214S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0960Block0000
