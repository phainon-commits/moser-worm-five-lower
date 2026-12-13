import Cloud.Route.Crop.AppliedLinksPart0768Block0077
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0077
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,26940,5,0),P768L26940S5O0.box),((768,26940,6,0),P768L26940S6O0.box),((768,26944,0,0),P768L26944S0O0.box),((768,26944,2,0),P768L26944S2O0.box),((768,26944,4,0),P768L26944S4O0.box),((768,26944,5,0),P768L26944S5O0.box),((768,26944,13,0),P768L26944S13O0.box),((768,26944,17,0),P768L26944S17O0.box),((768,26947,0,0),P768L26947S0O0.box),((768,26947,2,0),P768L26947S2O0.box),((768,26947,6,0),P768L26947S6O0.box),((768,26947,7,0),P768L26947S7O0.box),((768,26959,0,0),P768L26959S0O0.box),((768,26959,1,0),P768L26959S1O0.box),((768,26959,2,0),P768L26959S2O0.box),((768,26959,3,0),P768L26959S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L26940S5O0 : source (768,26940,5,0) = some P768L26940S5O0.box := rfl
theorem sourceP768L26940S6O0 : source (768,26940,6,0) = some P768L26940S6O0.box := rfl
theorem sourceP768L26944S0O0 : source (768,26944,0,0) = some P768L26944S0O0.box := rfl
theorem sourceP768L26944S2O0 : source (768,26944,2,0) = some P768L26944S2O0.box := rfl
theorem sourceP768L26944S4O0 : source (768,26944,4,0) = some P768L26944S4O0.box := rfl
theorem sourceP768L26944S5O0 : source (768,26944,5,0) = some P768L26944S5O0.box := rfl
theorem sourceP768L26944S13O0 : source (768,26944,13,0) = some P768L26944S13O0.box := rfl
theorem sourceP768L26944S17O0 : source (768,26944,17,0) = some P768L26944S17O0.box := rfl
theorem sourceP768L26947S0O0 : source (768,26947,0,0) = some P768L26947S0O0.box := rfl
theorem sourceP768L26947S2O0 : source (768,26947,2,0) = some P768L26947S2O0.box := rfl
theorem sourceP768L26947S6O0 : source (768,26947,6,0) = some P768L26947S6O0.box := rfl
theorem sourceP768L26947S7O0 : source (768,26947,7,0) = some P768L26947S7O0.box := rfl
theorem sourceP768L26959S0O0 : source (768,26959,0,0) = some P768L26959S0O0.box := rfl
theorem sourceP768L26959S1O0 : source (768,26959,1,0) = some P768L26959S1O0.box := rfl
theorem sourceP768L26959S2O0 : source (768,26959,2,0) = some P768L26959S2O0.box := rfl
theorem sourceP768L26959S3O0 : source (768,26959,3,0) = some P768L26959S3O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,26940,5,0) ∨ k = (768,26940,6,0) ∨ k = (768,26944,0,0) ∨ k = (768,26944,2,0) ∨ k = (768,26944,4,0) ∨ k = (768,26944,5,0) ∨ k = (768,26944,13,0) ∨ k = (768,26944,17,0) ∨ k = (768,26947,0,0) ∨ k = (768,26947,2,0) ∨ k = (768,26947,6,0) ∨ k = (768,26947,7,0) ∨ k = (768,26959,0,0) ∨ k = (768,26959,1,0) ∨ k = (768,26959,2,0) ∨ k = (768,26959,3,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L26940S5O0.box = b := Option.some.inj (sourceP768L26940S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0077.rowP768L26940S5O0 p w inside
  · subst k
    have same : P768L26940S6O0.box = b := Option.some.inj (sourceP768L26940S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0077.rowP768L26940S6O0 p w inside
  · subst k
    have same : P768L26944S0O0.box = b := Option.some.inj (sourceP768L26944S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0077.rowP768L26944S0O0 p w inside
  · subst k
    have same : P768L26944S2O0.box = b := Option.some.inj (sourceP768L26944S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0077.rowP768L26944S2O0 p w inside
  · subst k
    have same : P768L26944S4O0.box = b := Option.some.inj (sourceP768L26944S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0077.rowP768L26944S4O0 p w inside
  · subst k
    have same : P768L26944S5O0.box = b := Option.some.inj (sourceP768L26944S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0077.rowP768L26944S5O0 p w inside
  · subst k
    have same : P768L26944S13O0.box = b := Option.some.inj (sourceP768L26944S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0077.rowP768L26944S13O0 p w inside
  · subst k
    have same : P768L26944S17O0.box = b := Option.some.inj (sourceP768L26944S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0077.rowP768L26944S17O0 p w inside
  · subst k
    have same : P768L26947S0O0.box = b := Option.some.inj (sourceP768L26947S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0077.rowP768L26947S0O0 p w inside
  · subst k
    have same : P768L26947S2O0.box = b := Option.some.inj (sourceP768L26947S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0077.rowP768L26947S2O0 p w inside
  · subst k
    have same : P768L26947S6O0.box = b := Option.some.inj (sourceP768L26947S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0077.rowP768L26947S6O0 p w inside
  · subst k
    have same : P768L26947S7O0.box = b := Option.some.inj (sourceP768L26947S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0077.rowP768L26947S7O0 p w inside
  · subst k
    have same : P768L26959S0O0.box = b := Option.some.inj (sourceP768L26959S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0077.rowP768L26959S0O0 p w inside
  · subst k
    have same : P768L26959S1O0.box = b := Option.some.inj (sourceP768L26959S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0077.rowP768L26959S1O0 p w inside
  · subst k
    have same : P768L26959S2O0.box = b := Option.some.inj (sourceP768L26959S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0077.rowP768L26959S2O0 p w inside
  · subst k
    have same : P768L26959S3O0.box = b := Option.some.inj (sourceP768L26959S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0077.rowP768L26959S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0077
