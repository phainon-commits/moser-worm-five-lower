import Cloud.Route.Crop.AppliedLinksPart0031Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0031Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((31,77,0,0),P31L77S0O0.box),((31,77,1,0),P31L77S1O0.box),((31,106,0,0),P31L106S0O0.box),((31,106,2,0),P31L106S2O0.box),((31,106,3,0),P31L106S3O0.box),((31,109,0,0),P31L109S0O0.box),((31,109,1,0),P31L109S1O0.box),((31,109,2,0),P31L109S2O0.box),((31,109,4,0),P31L109S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP31L77S0O0 : source (31,77,0,0) = some P31L77S0O0.box := rfl
theorem sourceP31L77S1O0 : source (31,77,1,0) = some P31L77S1O0.box := rfl
theorem sourceP31L106S0O0 : source (31,106,0,0) = some P31L106S0O0.box := rfl
theorem sourceP31L106S2O0 : source (31,106,2,0) = some P31L106S2O0.box := rfl
theorem sourceP31L106S3O0 : source (31,106,3,0) = some P31L106S3O0.box := rfl
theorem sourceP31L109S0O0 : source (31,109,0,0) = some P31L109S0O0.box := rfl
theorem sourceP31L109S1O0 : source (31,109,1,0) = some P31L109S1O0.box := rfl
theorem sourceP31L109S2O0 : source (31,109,2,0) = some P31L109S2O0.box := rfl
theorem sourceP31L109S4O0 : source (31,109,4,0) = some P31L109S4O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (31,77,0,0) ∨ k = (31,77,1,0) ∨ k = (31,106,0,0) ∨ k = (31,106,2,0) ∨ k = (31,106,3,0) ∨ k = (31,109,0,0) ∨ k = (31,109,1,0) ∨ k = (31,109,2,0) ∨ k = (31,109,4,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0031.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · subst k
    have same : P31L77S0O0.box = b := Option.some.inj (sourceP31L77S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0031Block0000.rowP31L77S0O0 p w inside
  · subst k
    have same : P31L77S1O0.box = b := Option.some.inj (sourceP31L77S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0031Block0000.rowP31L77S1O0 p w inside
  · subst k
    have same : P31L106S0O0.box = b := Option.some.inj (sourceP31L106S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0031Block0000.rowP31L106S0O0 p w inside
  · subst k
    have same : P31L106S2O0.box = b := Option.some.inj (sourceP31L106S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0031Block0000.rowP31L106S2O0 p w inside
  · subst k
    have same : P31L106S3O0.box = b := Option.some.inj (sourceP31L106S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0031Block0000.rowP31L106S3O0 p w inside
  · subst k
    have same : P31L109S0O0.box = b := Option.some.inj (sourceP31L109S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0031Block0000.rowP31L109S0O0 p w inside
  · subst k
    have same : P31L109S1O0.box = b := Option.some.inj (sourceP31L109S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0031Block0000.rowP31L109S1O0 p w inside
  · subst k
    have same : P31L109S2O0.box = b := Option.some.inj (sourceP31L109S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0031Block0000.rowP31L109S2O0 p w inside
  · subst k
    have same : P31L109S4O0.box = b := Option.some.inj (sourceP31L109S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0031Block0000.rowP31L109S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0031Block0000
