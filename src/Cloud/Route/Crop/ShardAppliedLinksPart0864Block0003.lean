import Cloud.Route.Crop.AppliedLinksPart0864Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0864Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((864,3986,0,0),P864L3986S0O0.box),((864,3987,0,0),P864L3987S0O0.box),((864,4321,0,0),P864L4321S0O0.box),((864,4321,1,0),P864L4321S1O0.box),((864,4321,2,0),P864L4321S2O0.box),((864,4321,3,0),P864L4321S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP864L3986S0O0 : source (864,3986,0,0) = some P864L3986S0O0.box := rfl
theorem sourceP864L3987S0O0 : source (864,3987,0,0) = some P864L3987S0O0.box := rfl
theorem sourceP864L4321S0O0 : source (864,4321,0,0) = some P864L4321S0O0.box := rfl
theorem sourceP864L4321S1O0 : source (864,4321,1,0) = some P864L4321S1O0.box := rfl
theorem sourceP864L4321S2O0 : source (864,4321,2,0) = some P864L4321S2O0.box := rfl
theorem sourceP864L4321S3O0 : source (864,4321,3,0) = some P864L4321S3O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (864,3986,0,0) ∨ k = (864,3987,0,0) ∨ k = (864,4321,0,0) ∨ k = (864,4321,1,0) ∨ k = (864,4321,2,0) ∨ k = (864,4321,3,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0864.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5
  · subst k
    have same : P864L3986S0O0.box = b := Option.some.inj (sourceP864L3986S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0003.rowP864L3986S0O0 p w inside
  · subst k
    have same : P864L3987S0O0.box = b := Option.some.inj (sourceP864L3987S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0003.rowP864L3987S0O0 p w inside
  · subst k
    have same : P864L4321S0O0.box = b := Option.some.inj (sourceP864L4321S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0003.rowP864L4321S0O0 p w inside
  · subst k
    have same : P864L4321S1O0.box = b := Option.some.inj (sourceP864L4321S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0003.rowP864L4321S1O0 p w inside
  · subst k
    have same : P864L4321S2O0.box = b := Option.some.inj (sourceP864L4321S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0003.rowP864L4321S2O0 p w inside
  · subst k
    have same : P864L4321S3O0.box = b := Option.some.inj (sourceP864L4321S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0003.rowP864L4321S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0864Block0003
