import Cloud.Route.Crop.AppliedLinksPart0113Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,378,6,0),P113L378S6O0.box),((113,378,7,0),P113L378S7O0.box),((113,378,14,0),P113L378S14O0.box),((113,378,15,0),P113L378S15O0.box),((113,378,19,0),P113L378S19O0.box),((113,378,21,0),P113L378S21O0.box),((113,378,22,0),P113L378S22O0.box),((113,380,0,0),P113L380S0O0.box),((113,380,1,0),P113L380S1O0.box),((113,382,0,0),P113L382S0O0.box),((113,382,1,0),P113L382S1O0.box),((113,389,2,0),P113L389S2O0.box),((113,394,0,0),P113L394S0O0.box),((113,394,3,0),P113L394S3O0.box),((113,486,8,0),P113L486S8O0.box),((113,486,9,0),P113L486S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L378S6O0 : source (113,378,6,0) = some P113L378S6O0.box := rfl
theorem sourceP113L378S7O0 : source (113,378,7,0) = some P113L378S7O0.box := rfl
theorem sourceP113L378S14O0 : source (113,378,14,0) = some P113L378S14O0.box := rfl
theorem sourceP113L378S15O0 : source (113,378,15,0) = some P113L378S15O0.box := rfl
theorem sourceP113L378S19O0 : source (113,378,19,0) = some P113L378S19O0.box := rfl
theorem sourceP113L378S21O0 : source (113,378,21,0) = some P113L378S21O0.box := rfl
theorem sourceP113L378S22O0 : source (113,378,22,0) = some P113L378S22O0.box := rfl
theorem sourceP113L380S0O0 : source (113,380,0,0) = some P113L380S0O0.box := rfl
theorem sourceP113L380S1O0 : source (113,380,1,0) = some P113L380S1O0.box := rfl
theorem sourceP113L382S0O0 : source (113,382,0,0) = some P113L382S0O0.box := rfl
theorem sourceP113L382S1O0 : source (113,382,1,0) = some P113L382S1O0.box := rfl
theorem sourceP113L389S2O0 : source (113,389,2,0) = some P113L389S2O0.box := rfl
theorem sourceP113L394S0O0 : source (113,394,0,0) = some P113L394S0O0.box := rfl
theorem sourceP113L394S3O0 : source (113,394,3,0) = some P113L394S3O0.box := rfl
theorem sourceP113L486S8O0 : source (113,486,8,0) = some P113L486S8O0.box := rfl
theorem sourceP113L486S9O0 : source (113,486,9,0) = some P113L486S9O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,378,6,0) ∨ k = (113,378,7,0) ∨ k = (113,378,14,0) ∨ k = (113,378,15,0) ∨ k = (113,378,19,0) ∨ k = (113,378,21,0) ∨ k = (113,378,22,0) ∨ k = (113,380,0,0) ∨ k = (113,380,1,0) ∨ k = (113,382,0,0) ∨ k = (113,382,1,0) ∨ k = (113,389,2,0) ∨ k = (113,394,0,0) ∨ k = (113,394,3,0) ∨ k = (113,486,8,0) ∨ k = (113,486,9,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L378S6O0.box = b := Option.some.inj (sourceP113L378S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0006.rowP113L378S6O0 p w inside
  · subst k
    have same : P113L378S7O0.box = b := Option.some.inj (sourceP113L378S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0006.rowP113L378S7O0 p w inside
  · subst k
    have same : P113L378S14O0.box = b := Option.some.inj (sourceP113L378S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0006.rowP113L378S14O0 p w inside
  · subst k
    have same : P113L378S15O0.box = b := Option.some.inj (sourceP113L378S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0006.rowP113L378S15O0 p w inside
  · subst k
    have same : P113L378S19O0.box = b := Option.some.inj (sourceP113L378S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0006.rowP113L378S19O0 p w inside
  · subst k
    have same : P113L378S21O0.box = b := Option.some.inj (sourceP113L378S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0006.rowP113L378S21O0 p w inside
  · subst k
    have same : P113L378S22O0.box = b := Option.some.inj (sourceP113L378S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0006.rowP113L378S22O0 p w inside
  · subst k
    have same : P113L380S0O0.box = b := Option.some.inj (sourceP113L380S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0006.rowP113L380S0O0 p w inside
  · subst k
    have same : P113L380S1O0.box = b := Option.some.inj (sourceP113L380S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0006.rowP113L380S1O0 p w inside
  · subst k
    have same : P113L382S0O0.box = b := Option.some.inj (sourceP113L382S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0006.rowP113L382S0O0 p w inside
  · subst k
    have same : P113L382S1O0.box = b := Option.some.inj (sourceP113L382S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0006.rowP113L382S1O0 p w inside
  · subst k
    have same : P113L389S2O0.box = b := Option.some.inj (sourceP113L389S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0006.rowP113L389S2O0 p w inside
  · subst k
    have same : P113L394S0O0.box = b := Option.some.inj (sourceP113L394S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0006.rowP113L394S0O0 p w inside
  · subst k
    have same : P113L394S3O0.box = b := Option.some.inj (sourceP113L394S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0006.rowP113L394S3O0 p w inside
  · subst k
    have same : P113L486S8O0.box = b := Option.some.inj (sourceP113L486S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0006.rowP113L486S8O0 p w inside
  · subst k
    have same : P113L486S9O0.box = b := Option.some.inj (sourceP113L486S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0006.rowP113L486S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0006
