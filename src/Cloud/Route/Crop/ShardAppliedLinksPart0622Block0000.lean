import Cloud.Route.Crop.AppliedLinksPart0622Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0622Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((622,407,0,0),P622L407S0O0.box),((622,427,0,0),P622L427S0O0.box),((622,427,1,0),P622L427S1O0.box),((622,427,2,0),P622L427S2O0.box),((622,427,3,0),P622L427S3O0.box),((622,817,1,0),P622L817S1O0.box),((622,817,8,0),P622L817S8O0.box),((622,915,0,0),P622L915S0O0.box),((622,915,1,0),P622L915S1O0.box),((622,915,9,0),P622L915S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP622L407S0O0 : source (622,407,0,0) = some P622L407S0O0.box := rfl
theorem sourceP622L427S0O0 : source (622,427,0,0) = some P622L427S0O0.box := rfl
theorem sourceP622L427S1O0 : source (622,427,1,0) = some P622L427S1O0.box := rfl
theorem sourceP622L427S2O0 : source (622,427,2,0) = some P622L427S2O0.box := rfl
theorem sourceP622L427S3O0 : source (622,427,3,0) = some P622L427S3O0.box := rfl
theorem sourceP622L817S1O0 : source (622,817,1,0) = some P622L817S1O0.box := rfl
theorem sourceP622L817S8O0 : source (622,817,8,0) = some P622L817S8O0.box := rfl
theorem sourceP622L915S0O0 : source (622,915,0,0) = some P622L915S0O0.box := rfl
theorem sourceP622L915S1O0 : source (622,915,1,0) = some P622L915S1O0.box := rfl
theorem sourceP622L915S9O0 : source (622,915,9,0) = some P622L915S9O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (622,407,0,0) ∨ k = (622,427,0,0) ∨ k = (622,427,1,0) ∨ k = (622,427,2,0) ∨ k = (622,427,3,0) ∨ k = (622,817,1,0) ∨ k = (622,817,8,0) ∨ k = (622,915,0,0) ∨ k = (622,915,1,0) ∨ k = (622,915,9,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0622.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · subst k
    have same : P622L407S0O0.box = b := Option.some.inj (sourceP622L407S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0622Block0000.rowP622L407S0O0 p w inside
  · subst k
    have same : P622L427S0O0.box = b := Option.some.inj (sourceP622L427S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0622Block0000.rowP622L427S0O0 p w inside
  · subst k
    have same : P622L427S1O0.box = b := Option.some.inj (sourceP622L427S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0622Block0000.rowP622L427S1O0 p w inside
  · subst k
    have same : P622L427S2O0.box = b := Option.some.inj (sourceP622L427S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0622Block0000.rowP622L427S2O0 p w inside
  · subst k
    have same : P622L427S3O0.box = b := Option.some.inj (sourceP622L427S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0622Block0000.rowP622L427S3O0 p w inside
  · subst k
    have same : P622L817S1O0.box = b := Option.some.inj (sourceP622L817S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0622Block0000.rowP622L817S1O0 p w inside
  · subst k
    have same : P622L817S8O0.box = b := Option.some.inj (sourceP622L817S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0622Block0000.rowP622L817S8O0 p w inside
  · subst k
    have same : P622L915S0O0.box = b := Option.some.inj (sourceP622L915S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0622Block0000.rowP622L915S0O0 p w inside
  · subst k
    have same : P622L915S1O0.box = b := Option.some.inj (sourceP622L915S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0622Block0000.rowP622L915S1O0 p w inside
  · subst k
    have same : P622L915S9O0.box = b := Option.some.inj (sourceP622L915S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0622Block0000.rowP622L915S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0622Block0000
