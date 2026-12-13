import Cloud.Route.Crop.AppliedLinksPart0135Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0135Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((135,55,0,0),P135L55S0O0.box),((135,55,1,0),P135L55S1O0.box),((135,55,2,0),P135L55S2O0.box),((135,55,3,0),P135L55S3O0.box),((135,55,5,0),P135L55S5O0.box),((135,55,6,0),P135L55S6O0.box),((135,270,1,0),P135L270S1O0.box),((135,270,2,0),P135L270S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP135L55S0O0 : source (135,55,0,0) = some P135L55S0O0.box := rfl
theorem sourceP135L55S1O0 : source (135,55,1,0) = some P135L55S1O0.box := rfl
theorem sourceP135L55S2O0 : source (135,55,2,0) = some P135L55S2O0.box := rfl
theorem sourceP135L55S3O0 : source (135,55,3,0) = some P135L55S3O0.box := rfl
theorem sourceP135L55S5O0 : source (135,55,5,0) = some P135L55S5O0.box := rfl
theorem sourceP135L55S6O0 : source (135,55,6,0) = some P135L55S6O0.box := rfl
theorem sourceP135L270S1O0 : source (135,270,1,0) = some P135L270S1O0.box := rfl
theorem sourceP135L270S2O0 : source (135,270,2,0) = some P135L270S2O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (135,55,0,0) ∨ k = (135,55,1,0) ∨ k = (135,55,2,0) ∨ k = (135,55,3,0) ∨ k = (135,55,5,0) ∨ k = (135,55,6,0) ∨ k = (135,270,1,0) ∨ k = (135,270,2,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0135.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · subst k
    have same : P135L55S0O0.box = b := Option.some.inj (sourceP135L55S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0135Block0000.rowP135L55S0O0 p w inside
  · subst k
    have same : P135L55S1O0.box = b := Option.some.inj (sourceP135L55S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0135Block0000.rowP135L55S1O0 p w inside
  · subst k
    have same : P135L55S2O0.box = b := Option.some.inj (sourceP135L55S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0135Block0000.rowP135L55S2O0 p w inside
  · subst k
    have same : P135L55S3O0.box = b := Option.some.inj (sourceP135L55S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0135Block0000.rowP135L55S3O0 p w inside
  · subst k
    have same : P135L55S5O0.box = b := Option.some.inj (sourceP135L55S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0135Block0000.rowP135L55S5O0 p w inside
  · subst k
    have same : P135L55S6O0.box = b := Option.some.inj (sourceP135L55S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0135Block0000.rowP135L55S6O0 p w inside
  · subst k
    have same : P135L270S1O0.box = b := Option.some.inj (sourceP135L270S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0135Block0000.rowP135L270S1O0 p w inside
  · subst k
    have same : P135L270S2O0.box = b := Option.some.inj (sourceP135L270S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0135Block0000.rowP135L270S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0135Block0000
