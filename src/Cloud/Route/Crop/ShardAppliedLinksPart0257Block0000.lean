import Cloud.Route.Crop.AppliedLinksPart0257Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0257Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((257,682,0,0),P257L682S0O0.box),((257,682,1,0),P257L682S1O0.box),((257,682,2,0),P257L682S2O0.box),((257,682,3,0),P257L682S3O0.box),((257,682,4,0),P257L682S4O0.box),((257,936,0,0),P257L936S0O0.box),((257,936,1,0),P257L936S1O0.box),((257,936,3,0),P257L936S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP257L682S0O0 : source (257,682,0,0) = some P257L682S0O0.box := rfl
theorem sourceP257L682S1O0 : source (257,682,1,0) = some P257L682S1O0.box := rfl
theorem sourceP257L682S2O0 : source (257,682,2,0) = some P257L682S2O0.box := rfl
theorem sourceP257L682S3O0 : source (257,682,3,0) = some P257L682S3O0.box := rfl
theorem sourceP257L682S4O0 : source (257,682,4,0) = some P257L682S4O0.box := rfl
theorem sourceP257L936S0O0 : source (257,936,0,0) = some P257L936S0O0.box := rfl
theorem sourceP257L936S1O0 : source (257,936,1,0) = some P257L936S1O0.box := rfl
theorem sourceP257L936S3O0 : source (257,936,3,0) = some P257L936S3O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (257,682,0,0) ∨ k = (257,682,1,0) ∨ k = (257,682,2,0) ∨ k = (257,682,3,0) ∨ k = (257,682,4,0) ∨ k = (257,936,0,0) ∨ k = (257,936,1,0) ∨ k = (257,936,3,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0257.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · subst k
    have same : P257L682S0O0.box = b := Option.some.inj (sourceP257L682S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0257Block0000.rowP257L682S0O0 p w inside
  · subst k
    have same : P257L682S1O0.box = b := Option.some.inj (sourceP257L682S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0257Block0000.rowP257L682S1O0 p w inside
  · subst k
    have same : P257L682S2O0.box = b := Option.some.inj (sourceP257L682S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0257Block0000.rowP257L682S2O0 p w inside
  · subst k
    have same : P257L682S3O0.box = b := Option.some.inj (sourceP257L682S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0257Block0000.rowP257L682S3O0 p w inside
  · subst k
    have same : P257L682S4O0.box = b := Option.some.inj (sourceP257L682S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0257Block0000.rowP257L682S4O0 p w inside
  · subst k
    have same : P257L936S0O0.box = b := Option.some.inj (sourceP257L936S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0257Block0000.rowP257L936S0O0 p w inside
  · subst k
    have same : P257L936S1O0.box = b := Option.some.inj (sourceP257L936S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0257Block0000.rowP257L936S1O0 p w inside
  · subst k
    have same : P257L936S3O0.box = b := Option.some.inj (sourceP257L936S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0257Block0000.rowP257L936S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0257Block0000
