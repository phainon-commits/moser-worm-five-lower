import Cloud.Route.Crop.AppliedLinksPart0334Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0334Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((334,1814,14,0),P334L1814S14O0.box),((334,1815,1,0),P334L1815S1O0.box),((334,1817,2,0),P334L1817S2O0.box),((334,1817,3,0),P334L1817S3O0.box),((334,1817,5,0),P334L1817S5O0.box),((334,1817,6,0),P334L1817S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP334L1814S14O0 : source (334,1814,14,0) = some P334L1814S14O0.box := rfl
theorem sourceP334L1815S1O0 : source (334,1815,1,0) = some P334L1815S1O0.box := rfl
theorem sourceP334L1817S2O0 : source (334,1817,2,0) = some P334L1817S2O0.box := rfl
theorem sourceP334L1817S3O0 : source (334,1817,3,0) = some P334L1817S3O0.box := rfl
theorem sourceP334L1817S5O0 : source (334,1817,5,0) = some P334L1817S5O0.box := rfl
theorem sourceP334L1817S6O0 : source (334,1817,6,0) = some P334L1817S6O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (334,1814,14,0) ∨ k = (334,1815,1,0) ∨ k = (334,1817,2,0) ∨ k = (334,1817,3,0) ∨ k = (334,1817,5,0) ∨ k = (334,1817,6,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0334.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5
  · subst k
    have same : P334L1814S14O0.box = b := Option.some.inj (sourceP334L1814S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0006.rowP334L1814S14O0 p w inside
  · subst k
    have same : P334L1815S1O0.box = b := Option.some.inj (sourceP334L1815S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0006.rowP334L1815S1O0 p w inside
  · subst k
    have same : P334L1817S2O0.box = b := Option.some.inj (sourceP334L1817S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0006.rowP334L1817S2O0 p w inside
  · subst k
    have same : P334L1817S3O0.box = b := Option.some.inj (sourceP334L1817S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0006.rowP334L1817S3O0 p w inside
  · subst k
    have same : P334L1817S5O0.box = b := Option.some.inj (sourceP334L1817S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0006.rowP334L1817S5O0 p w inside
  · subst k
    have same : P334L1817S6O0.box = b := Option.some.inj (sourceP334L1817S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0006.rowP334L1817S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0334Block0006
