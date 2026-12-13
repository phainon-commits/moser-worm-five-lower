import Cloud.Route.Crop.AppliedLinksPart0878Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0878Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((878,1319,0,0),P878L1319S0O0.box),((878,1330,1,0),P878L1330S1O0.box),((878,1359,1,0),P878L1359S1O0.box),((878,1359,2,0),P878L1359S2O0.box),((878,1359,3,0),P878L1359S3O0.box),((878,1359,4,0),P878L1359S4O0.box),((878,1377,12,0),P878L1377S12O0.box),((878,1377,13,0),P878L1377S13O0.box),((878,1377,14,0),P878L1377S14O0.box),((878,1377,15,0),P878L1377S15O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP878L1319S0O0 : source (878,1319,0,0) = some P878L1319S0O0.box := rfl
theorem sourceP878L1330S1O0 : source (878,1330,1,0) = some P878L1330S1O0.box := rfl
theorem sourceP878L1359S1O0 : source (878,1359,1,0) = some P878L1359S1O0.box := rfl
theorem sourceP878L1359S2O0 : source (878,1359,2,0) = some P878L1359S2O0.box := rfl
theorem sourceP878L1359S3O0 : source (878,1359,3,0) = some P878L1359S3O0.box := rfl
theorem sourceP878L1359S4O0 : source (878,1359,4,0) = some P878L1359S4O0.box := rfl
theorem sourceP878L1377S12O0 : source (878,1377,12,0) = some P878L1377S12O0.box := rfl
theorem sourceP878L1377S13O0 : source (878,1377,13,0) = some P878L1377S13O0.box := rfl
theorem sourceP878L1377S14O0 : source (878,1377,14,0) = some P878L1377S14O0.box := rfl
theorem sourceP878L1377S15O0 : source (878,1377,15,0) = some P878L1377S15O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (878,1319,0,0) ∨ k = (878,1330,1,0) ∨ k = (878,1359,1,0) ∨ k = (878,1359,2,0) ∨ k = (878,1359,3,0) ∨ k = (878,1359,4,0) ∨ k = (878,1377,12,0) ∨ k = (878,1377,13,0) ∨ k = (878,1377,14,0) ∨ k = (878,1377,15,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0878.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · subst k
    have same : P878L1319S0O0.box = b := Option.some.inj (sourceP878L1319S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0003.rowP878L1319S0O0 p w inside
  · subst k
    have same : P878L1330S1O0.box = b := Option.some.inj (sourceP878L1330S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0003.rowP878L1330S1O0 p w inside
  · subst k
    have same : P878L1359S1O0.box = b := Option.some.inj (sourceP878L1359S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0003.rowP878L1359S1O0 p w inside
  · subst k
    have same : P878L1359S2O0.box = b := Option.some.inj (sourceP878L1359S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0003.rowP878L1359S2O0 p w inside
  · subst k
    have same : P878L1359S3O0.box = b := Option.some.inj (sourceP878L1359S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0003.rowP878L1359S3O0 p w inside
  · subst k
    have same : P878L1359S4O0.box = b := Option.some.inj (sourceP878L1359S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0003.rowP878L1359S4O0 p w inside
  · subst k
    have same : P878L1377S12O0.box = b := Option.some.inj (sourceP878L1377S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0003.rowP878L1377S12O0 p w inside
  · subst k
    have same : P878L1377S13O0.box = b := Option.some.inj (sourceP878L1377S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0003.rowP878L1377S13O0 p w inside
  · subst k
    have same : P878L1377S14O0.box = b := Option.some.inj (sourceP878L1377S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0003.rowP878L1377S14O0 p w inside
  · subst k
    have same : P878L1377S15O0.box = b := Option.some.inj (sourceP878L1377S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0878Block0003.rowP878L1377S15O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0878Block0003
