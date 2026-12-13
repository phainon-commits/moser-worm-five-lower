import Cloud.Route.Crop.AppliedLinksPart0262Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0262Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((262,142,2,0),P262L142S2O0.box),((262,143,0,0),P262L143S0O0.box),((262,143,1,0),P262L143S1O0.box),((262,144,0,0),P262L144S0O0.box),((262,144,1,0),P262L144S1O0.box),((262,144,3,0),P262L144S3O0.box),((262,158,2,0),P262L158S2O0.box),((262,158,3,0),P262L158S3O0.box),((262,158,6,0),P262L158S6O0.box),((262,158,7,0),P262L158S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP262L142S2O0 : source (262,142,2,0) = some P262L142S2O0.box := rfl
theorem sourceP262L143S0O0 : source (262,143,0,0) = some P262L143S0O0.box := rfl
theorem sourceP262L143S1O0 : source (262,143,1,0) = some P262L143S1O0.box := rfl
theorem sourceP262L144S0O0 : source (262,144,0,0) = some P262L144S0O0.box := rfl
theorem sourceP262L144S1O0 : source (262,144,1,0) = some P262L144S1O0.box := rfl
theorem sourceP262L144S3O0 : source (262,144,3,0) = some P262L144S3O0.box := rfl
theorem sourceP262L158S2O0 : source (262,158,2,0) = some P262L158S2O0.box := rfl
theorem sourceP262L158S3O0 : source (262,158,3,0) = some P262L158S3O0.box := rfl
theorem sourceP262L158S6O0 : source (262,158,6,0) = some P262L158S6O0.box := rfl
theorem sourceP262L158S7O0 : source (262,158,7,0) = some P262L158S7O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (262,142,2,0) ∨ k = (262,143,0,0) ∨ k = (262,143,1,0) ∨ k = (262,144,0,0) ∨ k = (262,144,1,0) ∨ k = (262,144,3,0) ∨ k = (262,158,2,0) ∨ k = (262,158,3,0) ∨ k = (262,158,6,0) ∨ k = (262,158,7,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0262.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · subst k
    have same : P262L142S2O0.box = b := Option.some.inj (sourceP262L142S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0002.rowP262L142S2O0 p w inside
  · subst k
    have same : P262L143S0O0.box = b := Option.some.inj (sourceP262L143S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0002.rowP262L143S0O0 p w inside
  · subst k
    have same : P262L143S1O0.box = b := Option.some.inj (sourceP262L143S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0002.rowP262L143S1O0 p w inside
  · subst k
    have same : P262L144S0O0.box = b := Option.some.inj (sourceP262L144S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0002.rowP262L144S0O0 p w inside
  · subst k
    have same : P262L144S1O0.box = b := Option.some.inj (sourceP262L144S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0002.rowP262L144S1O0 p w inside
  · subst k
    have same : P262L144S3O0.box = b := Option.some.inj (sourceP262L144S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0002.rowP262L144S3O0 p w inside
  · subst k
    have same : P262L158S2O0.box = b := Option.some.inj (sourceP262L158S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0002.rowP262L158S2O0 p w inside
  · subst k
    have same : P262L158S3O0.box = b := Option.some.inj (sourceP262L158S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0002.rowP262L158S3O0 p w inside
  · subst k
    have same : P262L158S6O0.box = b := Option.some.inj (sourceP262L158S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0002.rowP262L158S6O0 p w inside
  · subst k
    have same : P262L158S7O0.box = b := Option.some.inj (sourceP262L158S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0002.rowP262L158S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0262Block0002
