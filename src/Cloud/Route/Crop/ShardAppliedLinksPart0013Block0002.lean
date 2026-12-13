import Cloud.Route.Crop.AppliedLinksPart0013Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0013Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((13,799,12,0),P13L799S12O0.box),((13,799,13,0),P13L799S13O0.box),((13,799,15,0),P13L799S15O0.box),((13,804,0,0),P13L804S0O0.box),((13,804,1,0),P13L804S1O0.box),((13,804,2,0),P13L804S2O0.box),((13,804,3,0),P13L804S3O0.box),((13,804,4,0),P13L804S4O0.box),((13,831,0,0),P13L831S0O0.box),((13,831,1,0),P13L831S1O0.box),((13,831,2,0),P13L831S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP13L799S12O0 : source (13,799,12,0) = some P13L799S12O0.box := rfl
theorem sourceP13L799S13O0 : source (13,799,13,0) = some P13L799S13O0.box := rfl
theorem sourceP13L799S15O0 : source (13,799,15,0) = some P13L799S15O0.box := rfl
theorem sourceP13L804S0O0 : source (13,804,0,0) = some P13L804S0O0.box := rfl
theorem sourceP13L804S1O0 : source (13,804,1,0) = some P13L804S1O0.box := rfl
theorem sourceP13L804S2O0 : source (13,804,2,0) = some P13L804S2O0.box := rfl
theorem sourceP13L804S3O0 : source (13,804,3,0) = some P13L804S3O0.box := rfl
theorem sourceP13L804S4O0 : source (13,804,4,0) = some P13L804S4O0.box := rfl
theorem sourceP13L831S0O0 : source (13,831,0,0) = some P13L831S0O0.box := rfl
theorem sourceP13L831S1O0 : source (13,831,1,0) = some P13L831S1O0.box := rfl
theorem sourceP13L831S2O0 : source (13,831,2,0) = some P13L831S2O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (13,799,12,0) ∨ k = (13,799,13,0) ∨ k = (13,799,15,0) ∨ k = (13,804,0,0) ∨ k = (13,804,1,0) ∨ k = (13,804,2,0) ∨ k = (13,804,3,0) ∨ k = (13,804,4,0) ∨ k = (13,831,0,0) ∨ k = (13,831,1,0) ∨ k = (13,831,2,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0013.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · subst k
    have same : P13L799S12O0.box = b := Option.some.inj (sourceP13L799S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0002.rowP13L799S12O0 p w inside
  · subst k
    have same : P13L799S13O0.box = b := Option.some.inj (sourceP13L799S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0002.rowP13L799S13O0 p w inside
  · subst k
    have same : P13L799S15O0.box = b := Option.some.inj (sourceP13L799S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0002.rowP13L799S15O0 p w inside
  · subst k
    have same : P13L804S0O0.box = b := Option.some.inj (sourceP13L804S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0002.rowP13L804S0O0 p w inside
  · subst k
    have same : P13L804S1O0.box = b := Option.some.inj (sourceP13L804S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0002.rowP13L804S1O0 p w inside
  · subst k
    have same : P13L804S2O0.box = b := Option.some.inj (sourceP13L804S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0002.rowP13L804S2O0 p w inside
  · subst k
    have same : P13L804S3O0.box = b := Option.some.inj (sourceP13L804S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0002.rowP13L804S3O0 p w inside
  · subst k
    have same : P13L804S4O0.box = b := Option.some.inj (sourceP13L804S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0002.rowP13L804S4O0 p w inside
  · subst k
    have same : P13L831S0O0.box = b := Option.some.inj (sourceP13L831S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0002.rowP13L831S0O0 p w inside
  · subst k
    have same : P13L831S1O0.box = b := Option.some.inj (sourceP13L831S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0002.rowP13L831S1O0 p w inside
  · subst k
    have same : P13L831S2O0.box = b := Option.some.inj (sourceP13L831S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0002.rowP13L831S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0013Block0002
