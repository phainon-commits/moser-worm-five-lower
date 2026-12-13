import Cloud.Route.Crop.AppliedLinksPart0147Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0147Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((147,265,0,0),P147L265S0O0.box),((147,415,0,0),P147L415S0O0.box),((147,415,1,0),P147L415S1O0.box),((147,508,0,0),P147L508S0O0.box),((147,508,1,0),P147L508S1O0.box),((147,508,2,0),P147L508S2O0.box),((147,508,3,0),P147L508S3O0.box),((147,508,4,0),P147L508S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP147L265S0O0 : source (147,265,0,0) = some P147L265S0O0.box := rfl
theorem sourceP147L415S0O0 : source (147,415,0,0) = some P147L415S0O0.box := rfl
theorem sourceP147L415S1O0 : source (147,415,1,0) = some P147L415S1O0.box := rfl
theorem sourceP147L508S0O0 : source (147,508,0,0) = some P147L508S0O0.box := rfl
theorem sourceP147L508S1O0 : source (147,508,1,0) = some P147L508S1O0.box := rfl
theorem sourceP147L508S2O0 : source (147,508,2,0) = some P147L508S2O0.box := rfl
theorem sourceP147L508S3O0 : source (147,508,3,0) = some P147L508S3O0.box := rfl
theorem sourceP147L508S4O0 : source (147,508,4,0) = some P147L508S4O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (147,265,0,0) ∨ k = (147,415,0,0) ∨ k = (147,415,1,0) ∨ k = (147,508,0,0) ∨ k = (147,508,1,0) ∨ k = (147,508,2,0) ∨ k = (147,508,3,0) ∨ k = (147,508,4,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0147.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · subst k
    have same : P147L265S0O0.box = b := Option.some.inj (sourceP147L265S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0147Block0000.rowP147L265S0O0 p w inside
  · subst k
    have same : P147L415S0O0.box = b := Option.some.inj (sourceP147L415S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0147Block0000.rowP147L415S0O0 p w inside
  · subst k
    have same : P147L415S1O0.box = b := Option.some.inj (sourceP147L415S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0147Block0000.rowP147L415S1O0 p w inside
  · subst k
    have same : P147L508S0O0.box = b := Option.some.inj (sourceP147L508S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0147Block0000.rowP147L508S0O0 p w inside
  · subst k
    have same : P147L508S1O0.box = b := Option.some.inj (sourceP147L508S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0147Block0000.rowP147L508S1O0 p w inside
  · subst k
    have same : P147L508S2O0.box = b := Option.some.inj (sourceP147L508S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0147Block0000.rowP147L508S2O0 p w inside
  · subst k
    have same : P147L508S3O0.box = b := Option.some.inj (sourceP147L508S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0147Block0000.rowP147L508S3O0 p w inside
  · subst k
    have same : P147L508S4O0.box = b := Option.some.inj (sourceP147L508S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0147Block0000.rowP147L508S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0147Block0000
