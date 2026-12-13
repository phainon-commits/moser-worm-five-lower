import Cloud.Route.Crop.AppliedLinksPart0382Block0009
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,4672,4,0),P382L4672S4O0.box),((382,4672,8,0),P382L4672S8O0.box),((382,4672,11,0),P382L4672S11O0.box),((382,4672,13,0),P382L4672S13O0.box),((382,4672,15,0),P382L4672S15O0.box),((382,4672,18,0),P382L4672S18O0.box),((382,4672,20,0),P382L4672S20O0.box),((382,4672,21,0),P382L4672S21O0.box),((382,4672,22,0),P382L4672S22O0.box),((382,4672,23,0),P382L4672S23O0.box),((382,4672,24,0),P382L4672S24O0.box),((382,4672,25,0),P382L4672S25O0.box),((382,4672,26,0),P382L4672S26O0.box),((382,4672,27,0),P382L4672S27O0.box),((382,4672,28,0),P382L4672S28O0.box),((382,4678,0,0),P382L4678S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L4672S4O0 : source (382,4672,4,0) = some P382L4672S4O0.box := rfl
theorem sourceP382L4672S8O0 : source (382,4672,8,0) = some P382L4672S8O0.box := rfl
theorem sourceP382L4672S11O0 : source (382,4672,11,0) = some P382L4672S11O0.box := rfl
theorem sourceP382L4672S13O0 : source (382,4672,13,0) = some P382L4672S13O0.box := rfl
theorem sourceP382L4672S15O0 : source (382,4672,15,0) = some P382L4672S15O0.box := rfl
theorem sourceP382L4672S18O0 : source (382,4672,18,0) = some P382L4672S18O0.box := rfl
theorem sourceP382L4672S20O0 : source (382,4672,20,0) = some P382L4672S20O0.box := rfl
theorem sourceP382L4672S21O0 : source (382,4672,21,0) = some P382L4672S21O0.box := rfl
theorem sourceP382L4672S22O0 : source (382,4672,22,0) = some P382L4672S22O0.box := rfl
theorem sourceP382L4672S23O0 : source (382,4672,23,0) = some P382L4672S23O0.box := rfl
theorem sourceP382L4672S24O0 : source (382,4672,24,0) = some P382L4672S24O0.box := rfl
theorem sourceP382L4672S25O0 : source (382,4672,25,0) = some P382L4672S25O0.box := rfl
theorem sourceP382L4672S26O0 : source (382,4672,26,0) = some P382L4672S26O0.box := rfl
theorem sourceP382L4672S27O0 : source (382,4672,27,0) = some P382L4672S27O0.box := rfl
theorem sourceP382L4672S28O0 : source (382,4672,28,0) = some P382L4672S28O0.box := rfl
theorem sourceP382L4678S0O0 : source (382,4678,0,0) = some P382L4678S0O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,4672,4,0) ∨ k = (382,4672,8,0) ∨ k = (382,4672,11,0) ∨ k = (382,4672,13,0) ∨ k = (382,4672,15,0) ∨ k = (382,4672,18,0) ∨ k = (382,4672,20,0) ∨ k = (382,4672,21,0) ∨ k = (382,4672,22,0) ∨ k = (382,4672,23,0) ∨ k = (382,4672,24,0) ∨ k = (382,4672,25,0) ∨ k = (382,4672,26,0) ∨ k = (382,4672,27,0) ∨ k = (382,4672,28,0) ∨ k = (382,4678,0,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L4672S4O0.box = b := Option.some.inj (sourceP382L4672S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0009.rowP382L4672S4O0 p w inside
  · subst k
    have same : P382L4672S8O0.box = b := Option.some.inj (sourceP382L4672S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0009.rowP382L4672S8O0 p w inside
  · subst k
    have same : P382L4672S11O0.box = b := Option.some.inj (sourceP382L4672S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0009.rowP382L4672S11O0 p w inside
  · subst k
    have same : P382L4672S13O0.box = b := Option.some.inj (sourceP382L4672S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0009.rowP382L4672S13O0 p w inside
  · subst k
    have same : P382L4672S15O0.box = b := Option.some.inj (sourceP382L4672S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0009.rowP382L4672S15O0 p w inside
  · subst k
    have same : P382L4672S18O0.box = b := Option.some.inj (sourceP382L4672S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0009.rowP382L4672S18O0 p w inside
  · subst k
    have same : P382L4672S20O0.box = b := Option.some.inj (sourceP382L4672S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0009.rowP382L4672S20O0 p w inside
  · subst k
    have same : P382L4672S21O0.box = b := Option.some.inj (sourceP382L4672S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0009.rowP382L4672S21O0 p w inside
  · subst k
    have same : P382L4672S22O0.box = b := Option.some.inj (sourceP382L4672S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0009.rowP382L4672S22O0 p w inside
  · subst k
    have same : P382L4672S23O0.box = b := Option.some.inj (sourceP382L4672S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0009.rowP382L4672S23O0 p w inside
  · subst k
    have same : P382L4672S24O0.box = b := Option.some.inj (sourceP382L4672S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0009.rowP382L4672S24O0 p w inside
  · subst k
    have same : P382L4672S25O0.box = b := Option.some.inj (sourceP382L4672S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0009.rowP382L4672S25O0 p w inside
  · subst k
    have same : P382L4672S26O0.box = b := Option.some.inj (sourceP382L4672S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0009.rowP382L4672S26O0 p w inside
  · subst k
    have same : P382L4672S27O0.box = b := Option.some.inj (sourceP382L4672S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0009.rowP382L4672S27O0 p w inside
  · subst k
    have same : P382L4672S28O0.box = b := Option.some.inj (sourceP382L4672S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0009.rowP382L4672S28O0 p w inside
  · subst k
    have same : P382L4678S0O0.box = b := Option.some.inj (sourceP382L4678S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0009.rowP382L4678S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0009
