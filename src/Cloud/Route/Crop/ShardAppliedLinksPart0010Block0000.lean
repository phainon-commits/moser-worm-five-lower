import Cloud.Route.Crop.AppliedLinksPart0010Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0010Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((10,198,0,0),P10L198S0O0.box),((10,198,1,0),P10L198S1O0.box),((10,198,2,0),P10L198S2O0.box),((10,198,3,0),P10L198S3O0.box),((10,198,4,0),P10L198S4O0.box),((10,236,0,0),P10L236S0O0.box),((10,236,1,0),P10L236S1O0.box),((10,236,2,0),P10L236S2O0.box),((10,237,2,0),P10L237S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP10L198S0O0 : source (10,198,0,0) = some P10L198S0O0.box := rfl
theorem sourceP10L198S1O0 : source (10,198,1,0) = some P10L198S1O0.box := rfl
theorem sourceP10L198S2O0 : source (10,198,2,0) = some P10L198S2O0.box := rfl
theorem sourceP10L198S3O0 : source (10,198,3,0) = some P10L198S3O0.box := rfl
theorem sourceP10L198S4O0 : source (10,198,4,0) = some P10L198S4O0.box := rfl
theorem sourceP10L236S0O0 : source (10,236,0,0) = some P10L236S0O0.box := rfl
theorem sourceP10L236S1O0 : source (10,236,1,0) = some P10L236S1O0.box := rfl
theorem sourceP10L236S2O0 : source (10,236,2,0) = some P10L236S2O0.box := rfl
theorem sourceP10L237S2O0 : source (10,237,2,0) = some P10L237S2O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (10,198,0,0) ∨ k = (10,198,1,0) ∨ k = (10,198,2,0) ∨ k = (10,198,3,0) ∨ k = (10,198,4,0) ∨ k = (10,236,0,0) ∨ k = (10,236,1,0) ∨ k = (10,236,2,0) ∨ k = (10,237,2,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0010.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · subst k
    have same : P10L198S0O0.box = b := Option.some.inj (sourceP10L198S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0010Block0000.rowP10L198S0O0 p w inside
  · subst k
    have same : P10L198S1O0.box = b := Option.some.inj (sourceP10L198S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0010Block0000.rowP10L198S1O0 p w inside
  · subst k
    have same : P10L198S2O0.box = b := Option.some.inj (sourceP10L198S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0010Block0000.rowP10L198S2O0 p w inside
  · subst k
    have same : P10L198S3O0.box = b := Option.some.inj (sourceP10L198S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0010Block0000.rowP10L198S3O0 p w inside
  · subst k
    have same : P10L198S4O0.box = b := Option.some.inj (sourceP10L198S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0010Block0000.rowP10L198S4O0 p w inside
  · subst k
    have same : P10L236S0O0.box = b := Option.some.inj (sourceP10L236S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0010Block0000.rowP10L236S0O0 p w inside
  · subst k
    have same : P10L236S1O0.box = b := Option.some.inj (sourceP10L236S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0010Block0000.rowP10L236S1O0 p w inside
  · subst k
    have same : P10L236S2O0.box = b := Option.some.inj (sourceP10L236S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0010Block0000.rowP10L236S2O0 p w inside
  · subst k
    have same : P10L237S2O0.box = b := Option.some.inj (sourceP10L237S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0010Block0000.rowP10L237S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0010Block0000
