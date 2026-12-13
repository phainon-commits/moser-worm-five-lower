import Cloud.Route.Crop.AppliedLinksPart0768Block0014
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,11978,6,0),P768L11978S6O0.box),((768,11978,7,0),P768L11978S7O0.box),((768,12322,1,0),P768L12322S1O0.box),((768,12322,2,0),P768L12322S2O0.box),((768,12322,3,0),P768L12322S3O0.box),((768,12322,4,0),P768L12322S4O0.box),((768,12322,5,0),P768L12322S5O0.box),((768,12322,6,0),P768L12322S6O0.box),((768,12322,7,0),P768L12322S7O0.box),((768,12322,8,0),P768L12322S8O0.box),((768,12336,0,0),P768L12336S0O0.box),((768,12336,1,0),P768L12336S1O0.box),((768,12336,3,0),P768L12336S3O0.box),((768,12336,4,0),P768L12336S4O0.box),((768,12336,5,0),P768L12336S5O0.box),((768,12483,2,0),P768L12483S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L11978S6O0 : source (768,11978,6,0) = some P768L11978S6O0.box := rfl
theorem sourceP768L11978S7O0 : source (768,11978,7,0) = some P768L11978S7O0.box := rfl
theorem sourceP768L12322S1O0 : source (768,12322,1,0) = some P768L12322S1O0.box := rfl
theorem sourceP768L12322S2O0 : source (768,12322,2,0) = some P768L12322S2O0.box := rfl
theorem sourceP768L12322S3O0 : source (768,12322,3,0) = some P768L12322S3O0.box := rfl
theorem sourceP768L12322S4O0 : source (768,12322,4,0) = some P768L12322S4O0.box := rfl
theorem sourceP768L12322S5O0 : source (768,12322,5,0) = some P768L12322S5O0.box := rfl
theorem sourceP768L12322S6O0 : source (768,12322,6,0) = some P768L12322S6O0.box := rfl
theorem sourceP768L12322S7O0 : source (768,12322,7,0) = some P768L12322S7O0.box := rfl
theorem sourceP768L12322S8O0 : source (768,12322,8,0) = some P768L12322S8O0.box := rfl
theorem sourceP768L12336S0O0 : source (768,12336,0,0) = some P768L12336S0O0.box := rfl
theorem sourceP768L12336S1O0 : source (768,12336,1,0) = some P768L12336S1O0.box := rfl
theorem sourceP768L12336S3O0 : source (768,12336,3,0) = some P768L12336S3O0.box := rfl
theorem sourceP768L12336S4O0 : source (768,12336,4,0) = some P768L12336S4O0.box := rfl
theorem sourceP768L12336S5O0 : source (768,12336,5,0) = some P768L12336S5O0.box := rfl
theorem sourceP768L12483S2O0 : source (768,12483,2,0) = some P768L12483S2O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,11978,6,0) ∨ k = (768,11978,7,0) ∨ k = (768,12322,1,0) ∨ k = (768,12322,2,0) ∨ k = (768,12322,3,0) ∨ k = (768,12322,4,0) ∨ k = (768,12322,5,0) ∨ k = (768,12322,6,0) ∨ k = (768,12322,7,0) ∨ k = (768,12322,8,0) ∨ k = (768,12336,0,0) ∨ k = (768,12336,1,0) ∨ k = (768,12336,3,0) ∨ k = (768,12336,4,0) ∨ k = (768,12336,5,0) ∨ k = (768,12483,2,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L11978S6O0.box = b := Option.some.inj (sourceP768L11978S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0014.rowP768L11978S6O0 p w inside
  · subst k
    have same : P768L11978S7O0.box = b := Option.some.inj (sourceP768L11978S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0014.rowP768L11978S7O0 p w inside
  · subst k
    have same : P768L12322S1O0.box = b := Option.some.inj (sourceP768L12322S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0014.rowP768L12322S1O0 p w inside
  · subst k
    have same : P768L12322S2O0.box = b := Option.some.inj (sourceP768L12322S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0014.rowP768L12322S2O0 p w inside
  · subst k
    have same : P768L12322S3O0.box = b := Option.some.inj (sourceP768L12322S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0014.rowP768L12322S3O0 p w inside
  · subst k
    have same : P768L12322S4O0.box = b := Option.some.inj (sourceP768L12322S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0014.rowP768L12322S4O0 p w inside
  · subst k
    have same : P768L12322S5O0.box = b := Option.some.inj (sourceP768L12322S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0014.rowP768L12322S5O0 p w inside
  · subst k
    have same : P768L12322S6O0.box = b := Option.some.inj (sourceP768L12322S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0014.rowP768L12322S6O0 p w inside
  · subst k
    have same : P768L12322S7O0.box = b := Option.some.inj (sourceP768L12322S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0014.rowP768L12322S7O0 p w inside
  · subst k
    have same : P768L12322S8O0.box = b := Option.some.inj (sourceP768L12322S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0014.rowP768L12322S8O0 p w inside
  · subst k
    have same : P768L12336S0O0.box = b := Option.some.inj (sourceP768L12336S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0014.rowP768L12336S0O0 p w inside
  · subst k
    have same : P768L12336S1O0.box = b := Option.some.inj (sourceP768L12336S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0014.rowP768L12336S1O0 p w inside
  · subst k
    have same : P768L12336S3O0.box = b := Option.some.inj (sourceP768L12336S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0014.rowP768L12336S3O0 p w inside
  · subst k
    have same : P768L12336S4O0.box = b := Option.some.inj (sourceP768L12336S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0014.rowP768L12336S4O0 p w inside
  · subst k
    have same : P768L12336S5O0.box = b := Option.some.inj (sourceP768L12336S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0014.rowP768L12336S5O0 p w inside
  · subst k
    have same : P768L12483S2O0.box = b := Option.some.inj (sourceP768L12483S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0014.rowP768L12483S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0014
