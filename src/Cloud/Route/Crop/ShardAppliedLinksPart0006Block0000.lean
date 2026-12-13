import Cloud.Route.Crop.AppliedLinksPart0006Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0006Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((6,27,1,0),P6L27S1O0.box),((6,32,0,0),P6L32S0O0.box),((6,32,1,0),P6L32S1O0.box),((6,32,2,0),P6L32S2O0.box),((6,32,3,0),P6L32S3O0.box),((6,32,5,0),P6L32S5O0.box),((6,32,6,0),P6L32S6O0.box),((6,75,0,0),P6L75S0O0.box),((6,75,1,0),P6L75S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP6L27S1O0 : source (6,27,1,0) = some P6L27S1O0.box := rfl
theorem sourceP6L32S0O0 : source (6,32,0,0) = some P6L32S0O0.box := rfl
theorem sourceP6L32S1O0 : source (6,32,1,0) = some P6L32S1O0.box := rfl
theorem sourceP6L32S2O0 : source (6,32,2,0) = some P6L32S2O0.box := rfl
theorem sourceP6L32S3O0 : source (6,32,3,0) = some P6L32S3O0.box := rfl
theorem sourceP6L32S5O0 : source (6,32,5,0) = some P6L32S5O0.box := rfl
theorem sourceP6L32S6O0 : source (6,32,6,0) = some P6L32S6O0.box := rfl
theorem sourceP6L75S0O0 : source (6,75,0,0) = some P6L75S0O0.box := rfl
theorem sourceP6L75S1O0 : source (6,75,1,0) = some P6L75S1O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (6,27,1,0) ∨ k = (6,32,0,0) ∨ k = (6,32,1,0) ∨ k = (6,32,2,0) ∨ k = (6,32,3,0) ∨ k = (6,32,5,0) ∨ k = (6,32,6,0) ∨ k = (6,75,0,0) ∨ k = (6,75,1,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0006.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · subst k
    have same : P6L27S1O0.box = b := Option.some.inj (sourceP6L27S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0006Block0000.rowP6L27S1O0 p w inside
  · subst k
    have same : P6L32S0O0.box = b := Option.some.inj (sourceP6L32S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0006Block0000.rowP6L32S0O0 p w inside
  · subst k
    have same : P6L32S1O0.box = b := Option.some.inj (sourceP6L32S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0006Block0000.rowP6L32S1O0 p w inside
  · subst k
    have same : P6L32S2O0.box = b := Option.some.inj (sourceP6L32S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0006Block0000.rowP6L32S2O0 p w inside
  · subst k
    have same : P6L32S3O0.box = b := Option.some.inj (sourceP6L32S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0006Block0000.rowP6L32S3O0 p w inside
  · subst k
    have same : P6L32S5O0.box = b := Option.some.inj (sourceP6L32S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0006Block0000.rowP6L32S5O0 p w inside
  · subst k
    have same : P6L32S6O0.box = b := Option.some.inj (sourceP6L32S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0006Block0000.rowP6L32S6O0 p w inside
  · subst k
    have same : P6L75S0O0.box = b := Option.some.inj (sourceP6L75S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0006Block0000.rowP6L75S0O0 p w inside
  · subst k
    have same : P6L75S1O0.box = b := Option.some.inj (sourceP6L75S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0006Block0000.rowP6L75S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0006Block0000
