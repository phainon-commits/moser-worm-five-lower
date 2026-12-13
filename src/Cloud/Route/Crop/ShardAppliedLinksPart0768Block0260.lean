import Cloud.Route.Crop.AppliedLinksPart0768Block0260
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0260
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,34765,0,0),P768L34765S0O0.box),((768,34766,4,0),P768L34766S4O0.box),((768,34766,7,0),P768L34766S7O0.box),((768,34766,9,0),P768L34766S9O0.box),((768,34766,11,0),P768L34766S11O0.box),((768,34766,14,0),P768L34766S14O0.box),((768,34766,16,0),P768L34766S16O0.box),((768,34767,3,0),P768L34767S3O0.box),((768,34769,0,0),P768L34769S0O0.box),((768,34779,2,0),P768L34779S2O0.box),((768,34779,3,0),P768L34779S3O0.box),((768,34781,0,0),P768L34781S0O0.box),((768,34781,1,0),P768L34781S1O0.box),((768,34783,1,0),P768L34783S1O0.box),((768,34783,4,0),P768L34783S4O0.box),((768,34783,7,0),P768L34783S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L34765S0O0 : source (768,34765,0,0) = some P768L34765S0O0.box := rfl
theorem sourceP768L34766S4O0 : source (768,34766,4,0) = some P768L34766S4O0.box := rfl
theorem sourceP768L34766S7O0 : source (768,34766,7,0) = some P768L34766S7O0.box := rfl
theorem sourceP768L34766S9O0 : source (768,34766,9,0) = some P768L34766S9O0.box := rfl
theorem sourceP768L34766S11O0 : source (768,34766,11,0) = some P768L34766S11O0.box := rfl
theorem sourceP768L34766S14O0 : source (768,34766,14,0) = some P768L34766S14O0.box := rfl
theorem sourceP768L34766S16O0 : source (768,34766,16,0) = some P768L34766S16O0.box := rfl
theorem sourceP768L34767S3O0 : source (768,34767,3,0) = some P768L34767S3O0.box := rfl
theorem sourceP768L34769S0O0 : source (768,34769,0,0) = some P768L34769S0O0.box := rfl
theorem sourceP768L34779S2O0 : source (768,34779,2,0) = some P768L34779S2O0.box := rfl
theorem sourceP768L34779S3O0 : source (768,34779,3,0) = some P768L34779S3O0.box := rfl
theorem sourceP768L34781S0O0 : source (768,34781,0,0) = some P768L34781S0O0.box := rfl
theorem sourceP768L34781S1O0 : source (768,34781,1,0) = some P768L34781S1O0.box := rfl
theorem sourceP768L34783S1O0 : source (768,34783,1,0) = some P768L34783S1O0.box := rfl
theorem sourceP768L34783S4O0 : source (768,34783,4,0) = some P768L34783S4O0.box := rfl
theorem sourceP768L34783S7O0 : source (768,34783,7,0) = some P768L34783S7O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,34765,0,0) ∨ k = (768,34766,4,0) ∨ k = (768,34766,7,0) ∨ k = (768,34766,9,0) ∨ k = (768,34766,11,0) ∨ k = (768,34766,14,0) ∨ k = (768,34766,16,0) ∨ k = (768,34767,3,0) ∨ k = (768,34769,0,0) ∨ k = (768,34779,2,0) ∨ k = (768,34779,3,0) ∨ k = (768,34781,0,0) ∨ k = (768,34781,1,0) ∨ k = (768,34783,1,0) ∨ k = (768,34783,4,0) ∨ k = (768,34783,7,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L34765S0O0.box = b := Option.some.inj (sourceP768L34765S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0260.rowP768L34765S0O0 p w inside
  · subst k
    have same : P768L34766S4O0.box = b := Option.some.inj (sourceP768L34766S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0260.rowP768L34766S4O0 p w inside
  · subst k
    have same : P768L34766S7O0.box = b := Option.some.inj (sourceP768L34766S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0260.rowP768L34766S7O0 p w inside
  · subst k
    have same : P768L34766S9O0.box = b := Option.some.inj (sourceP768L34766S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0260.rowP768L34766S9O0 p w inside
  · subst k
    have same : P768L34766S11O0.box = b := Option.some.inj (sourceP768L34766S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0260.rowP768L34766S11O0 p w inside
  · subst k
    have same : P768L34766S14O0.box = b := Option.some.inj (sourceP768L34766S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0260.rowP768L34766S14O0 p w inside
  · subst k
    have same : P768L34766S16O0.box = b := Option.some.inj (sourceP768L34766S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0260.rowP768L34766S16O0 p w inside
  · subst k
    have same : P768L34767S3O0.box = b := Option.some.inj (sourceP768L34767S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0260.rowP768L34767S3O0 p w inside
  · subst k
    have same : P768L34769S0O0.box = b := Option.some.inj (sourceP768L34769S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0260.rowP768L34769S0O0 p w inside
  · subst k
    have same : P768L34779S2O0.box = b := Option.some.inj (sourceP768L34779S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0260.rowP768L34779S2O0 p w inside
  · subst k
    have same : P768L34779S3O0.box = b := Option.some.inj (sourceP768L34779S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0260.rowP768L34779S3O0 p w inside
  · subst k
    have same : P768L34781S0O0.box = b := Option.some.inj (sourceP768L34781S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0260.rowP768L34781S0O0 p w inside
  · subst k
    have same : P768L34781S1O0.box = b := Option.some.inj (sourceP768L34781S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0260.rowP768L34781S1O0 p w inside
  · subst k
    have same : P768L34783S1O0.box = b := Option.some.inj (sourceP768L34783S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0260.rowP768L34783S1O0 p w inside
  · subst k
    have same : P768L34783S4O0.box = b := Option.some.inj (sourceP768L34783S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0260.rowP768L34783S4O0 p w inside
  · subst k
    have same : P768L34783S7O0.box = b := Option.some.inj (sourceP768L34783S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0260.rowP768L34783S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0260
