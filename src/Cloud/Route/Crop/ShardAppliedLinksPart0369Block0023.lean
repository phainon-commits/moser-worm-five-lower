import Cloud.Route.Crop.AppliedLinksPart0369Block0023
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0023
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,2969,0,0),P369L2969S0O0.box),((369,2969,1,0),P369L2969S1O0.box),((369,2989,1,0),P369L2989S1O0.box),((369,2989,4,0),P369L2989S4O0.box),((369,2989,5,0),P369L2989S5O0.box),((369,2989,6,0),P369L2989S6O0.box),((369,3034,1,0),P369L3034S1O0.box),((369,3055,4,0),P369L3055S4O0.box),((369,3060,1,0),P369L3060S1O0.box),((369,3060,2,0),P369L3060S2O0.box),((369,3136,2,0),P369L3136S2O0.box),((369,3136,3,0),P369L3136S3O0.box),((369,3136,4,0),P369L3136S4O0.box),((369,3275,0,0),P369L3275S0O0.box),((369,3275,1,0),P369L3275S1O0.box),((369,3275,3,0),P369L3275S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L2969S0O0 : source (369,2969,0,0) = some P369L2969S0O0.box := rfl
theorem sourceP369L2969S1O0 : source (369,2969,1,0) = some P369L2969S1O0.box := rfl
theorem sourceP369L2989S1O0 : source (369,2989,1,0) = some P369L2989S1O0.box := rfl
theorem sourceP369L2989S4O0 : source (369,2989,4,0) = some P369L2989S4O0.box := rfl
theorem sourceP369L2989S5O0 : source (369,2989,5,0) = some P369L2989S5O0.box := rfl
theorem sourceP369L2989S6O0 : source (369,2989,6,0) = some P369L2989S6O0.box := rfl
theorem sourceP369L3034S1O0 : source (369,3034,1,0) = some P369L3034S1O0.box := rfl
theorem sourceP369L3055S4O0 : source (369,3055,4,0) = some P369L3055S4O0.box := rfl
theorem sourceP369L3060S1O0 : source (369,3060,1,0) = some P369L3060S1O0.box := rfl
theorem sourceP369L3060S2O0 : source (369,3060,2,0) = some P369L3060S2O0.box := rfl
theorem sourceP369L3136S2O0 : source (369,3136,2,0) = some P369L3136S2O0.box := rfl
theorem sourceP369L3136S3O0 : source (369,3136,3,0) = some P369L3136S3O0.box := rfl
theorem sourceP369L3136S4O0 : source (369,3136,4,0) = some P369L3136S4O0.box := rfl
theorem sourceP369L3275S0O0 : source (369,3275,0,0) = some P369L3275S0O0.box := rfl
theorem sourceP369L3275S1O0 : source (369,3275,1,0) = some P369L3275S1O0.box := rfl
theorem sourceP369L3275S3O0 : source (369,3275,3,0) = some P369L3275S3O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,2969,0,0) ∨ k = (369,2969,1,0) ∨ k = (369,2989,1,0) ∨ k = (369,2989,4,0) ∨ k = (369,2989,5,0) ∨ k = (369,2989,6,0) ∨ k = (369,3034,1,0) ∨ k = (369,3055,4,0) ∨ k = (369,3060,1,0) ∨ k = (369,3060,2,0) ∨ k = (369,3136,2,0) ∨ k = (369,3136,3,0) ∨ k = (369,3136,4,0) ∨ k = (369,3275,0,0) ∨ k = (369,3275,1,0) ∨ k = (369,3275,3,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L2969S0O0.box = b := Option.some.inj (sourceP369L2969S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0023.rowP369L2969S0O0 p w inside
  · subst k
    have same : P369L2969S1O0.box = b := Option.some.inj (sourceP369L2969S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0023.rowP369L2969S1O0 p w inside
  · subst k
    have same : P369L2989S1O0.box = b := Option.some.inj (sourceP369L2989S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0023.rowP369L2989S1O0 p w inside
  · subst k
    have same : P369L2989S4O0.box = b := Option.some.inj (sourceP369L2989S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0023.rowP369L2989S4O0 p w inside
  · subst k
    have same : P369L2989S5O0.box = b := Option.some.inj (sourceP369L2989S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0023.rowP369L2989S5O0 p w inside
  · subst k
    have same : P369L2989S6O0.box = b := Option.some.inj (sourceP369L2989S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0023.rowP369L2989S6O0 p w inside
  · subst k
    have same : P369L3034S1O0.box = b := Option.some.inj (sourceP369L3034S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0023.rowP369L3034S1O0 p w inside
  · subst k
    have same : P369L3055S4O0.box = b := Option.some.inj (sourceP369L3055S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0023.rowP369L3055S4O0 p w inside
  · subst k
    have same : P369L3060S1O0.box = b := Option.some.inj (sourceP369L3060S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0023.rowP369L3060S1O0 p w inside
  · subst k
    have same : P369L3060S2O0.box = b := Option.some.inj (sourceP369L3060S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0023.rowP369L3060S2O0 p w inside
  · subst k
    have same : P369L3136S2O0.box = b := Option.some.inj (sourceP369L3136S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0023.rowP369L3136S2O0 p w inside
  · subst k
    have same : P369L3136S3O0.box = b := Option.some.inj (sourceP369L3136S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0023.rowP369L3136S3O0 p w inside
  · subst k
    have same : P369L3136S4O0.box = b := Option.some.inj (sourceP369L3136S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0023.rowP369L3136S4O0 p w inside
  · subst k
    have same : P369L3275S0O0.box = b := Option.some.inj (sourceP369L3275S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0023.rowP369L3275S0O0 p w inside
  · subst k
    have same : P369L3275S1O0.box = b := Option.some.inj (sourceP369L3275S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0023.rowP369L3275S1O0 p w inside
  · subst k
    have same : P369L3275S3O0.box = b := Option.some.inj (sourceP369L3275S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0023.rowP369L3275S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0023
