import Cloud.Route.Crop.AppliedLinksPart0659Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0659Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((659,632,0,0),P659L632S0O0.box),((659,662,0,0),P659L662S0O0.box),((659,937,1,0),P659L937S1O0.box),((659,937,2,0),P659L937S2O0.box),((659,937,3,0),P659L937S3O0.box),((659,939,0,0),P659L939S0O0.box),((659,939,1,0),P659L939S1O0.box),((659,976,4,0),P659L976S4O0.box),((659,976,5,0),P659L976S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP659L632S0O0 : source (659,632,0,0) = some P659L632S0O0.box := rfl
theorem sourceP659L662S0O0 : source (659,662,0,0) = some P659L662S0O0.box := rfl
theorem sourceP659L937S1O0 : source (659,937,1,0) = some P659L937S1O0.box := rfl
theorem sourceP659L937S2O0 : source (659,937,2,0) = some P659L937S2O0.box := rfl
theorem sourceP659L937S3O0 : source (659,937,3,0) = some P659L937S3O0.box := rfl
theorem sourceP659L939S0O0 : source (659,939,0,0) = some P659L939S0O0.box := rfl
theorem sourceP659L939S1O0 : source (659,939,1,0) = some P659L939S1O0.box := rfl
theorem sourceP659L976S4O0 : source (659,976,4,0) = some P659L976S4O0.box := rfl
theorem sourceP659L976S5O0 : source (659,976,5,0) = some P659L976S5O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (659,632,0,0) ∨ k = (659,662,0,0) ∨ k = (659,937,1,0) ∨ k = (659,937,2,0) ∨ k = (659,937,3,0) ∨ k = (659,939,0,0) ∨ k = (659,939,1,0) ∨ k = (659,976,4,0) ∨ k = (659,976,5,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0659.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · subst k
    have same : P659L632S0O0.box = b := Option.some.inj (sourceP659L632S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0659Block0000.rowP659L632S0O0 p w inside
  · subst k
    have same : P659L662S0O0.box = b := Option.some.inj (sourceP659L662S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0659Block0000.rowP659L662S0O0 p w inside
  · subst k
    have same : P659L937S1O0.box = b := Option.some.inj (sourceP659L937S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0659Block0000.rowP659L937S1O0 p w inside
  · subst k
    have same : P659L937S2O0.box = b := Option.some.inj (sourceP659L937S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0659Block0000.rowP659L937S2O0 p w inside
  · subst k
    have same : P659L937S3O0.box = b := Option.some.inj (sourceP659L937S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0659Block0000.rowP659L937S3O0 p w inside
  · subst k
    have same : P659L939S0O0.box = b := Option.some.inj (sourceP659L939S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0659Block0000.rowP659L939S0O0 p w inside
  · subst k
    have same : P659L939S1O0.box = b := Option.some.inj (sourceP659L939S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0659Block0000.rowP659L939S1O0 p w inside
  · subst k
    have same : P659L976S4O0.box = b := Option.some.inj (sourceP659L976S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0659Block0000.rowP659L976S4O0 p w inside
  · subst k
    have same : P659L976S5O0.box = b := Option.some.inj (sourceP659L976S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0659Block0000.rowP659L976S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0659Block0000
