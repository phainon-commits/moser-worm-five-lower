import Cloud.Route.Crop.AppliedLinksPart0898Block0019
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0019
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((898,3713,1,0),P898L3713S1O0.box),((898,3713,2,0),P898L3713S2O0.box),((898,3713,3,0),P898L3713S3O0.box),((898,3723,0,0),P898L3723S0O0.box),((898,3723,1,0),P898L3723S1O0.box),((898,3723,2,0),P898L3723S2O0.box),((898,3723,4,0),P898L3723S4O0.box),((898,3807,1,0),P898L3807S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP898L3713S1O0 : source (898,3713,1,0) = some P898L3713S1O0.box := rfl
theorem sourceP898L3713S2O0 : source (898,3713,2,0) = some P898L3713S2O0.box := rfl
theorem sourceP898L3713S3O0 : source (898,3713,3,0) = some P898L3713S3O0.box := rfl
theorem sourceP898L3723S0O0 : source (898,3723,0,0) = some P898L3723S0O0.box := rfl
theorem sourceP898L3723S1O0 : source (898,3723,1,0) = some P898L3723S1O0.box := rfl
theorem sourceP898L3723S2O0 : source (898,3723,2,0) = some P898L3723S2O0.box := rfl
theorem sourceP898L3723S4O0 : source (898,3723,4,0) = some P898L3723S4O0.box := rfl
theorem sourceP898L3807S1O0 : source (898,3807,1,0) = some P898L3807S1O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (898,3713,1,0) ∨ k = (898,3713,2,0) ∨ k = (898,3713,3,0) ∨ k = (898,3723,0,0) ∨ k = (898,3723,1,0) ∨ k = (898,3723,2,0) ∨ k = (898,3723,4,0) ∨ k = (898,3807,1,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0898.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · subst k
    have same : P898L3713S1O0.box = b := Option.some.inj (sourceP898L3713S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0019.rowP898L3713S1O0 p w inside
  · subst k
    have same : P898L3713S2O0.box = b := Option.some.inj (sourceP898L3713S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0019.rowP898L3713S2O0 p w inside
  · subst k
    have same : P898L3713S3O0.box = b := Option.some.inj (sourceP898L3713S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0019.rowP898L3713S3O0 p w inside
  · subst k
    have same : P898L3723S0O0.box = b := Option.some.inj (sourceP898L3723S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0019.rowP898L3723S0O0 p w inside
  · subst k
    have same : P898L3723S1O0.box = b := Option.some.inj (sourceP898L3723S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0019.rowP898L3723S1O0 p w inside
  · subst k
    have same : P898L3723S2O0.box = b := Option.some.inj (sourceP898L3723S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0019.rowP898L3723S2O0 p w inside
  · subst k
    have same : P898L3723S4O0.box = b := Option.some.inj (sourceP898L3723S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0019.rowP898L3723S4O0 p w inside
  · subst k
    have same : P898L3807S1O0.box = b := Option.some.inj (sourceP898L3807S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0898Block0019.rowP898L3807S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0898Block0019
