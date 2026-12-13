import Cloud.Route.Crop.AppliedLinksPart0768Block0181
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0181
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,28867,6,0),P768L28867S6O0.box),((768,28867,7,0),P768L28867S7O0.box),((768,28867,8,0),P768L28867S8O0.box),((768,28867,9,0),P768L28867S9O0.box),((768,28868,5,0),P768L28868S5O0.box),((768,28868,6,0),P768L28868S6O0.box),((768,28868,7,0),P768L28868S7O0.box),((768,28868,8,0),P768L28868S8O0.box),((768,28870,2,0),P768L28870S2O0.box),((768,28870,4,0),P768L28870S4O0.box),((768,28870,5,0),P768L28870S5O0.box),((768,28870,11,0),P768L28870S11O0.box),((768,28870,12,0),P768L28870S12O0.box),((768,28871,12,0),P768L28871S12O0.box),((768,28871,13,0),P768L28871S13O0.box),((768,28875,1,0),P768L28875S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L28867S6O0 : source (768,28867,6,0) = some P768L28867S6O0.box := rfl
theorem sourceP768L28867S7O0 : source (768,28867,7,0) = some P768L28867S7O0.box := rfl
theorem sourceP768L28867S8O0 : source (768,28867,8,0) = some P768L28867S8O0.box := rfl
theorem sourceP768L28867S9O0 : source (768,28867,9,0) = some P768L28867S9O0.box := rfl
theorem sourceP768L28868S5O0 : source (768,28868,5,0) = some P768L28868S5O0.box := rfl
theorem sourceP768L28868S6O0 : source (768,28868,6,0) = some P768L28868S6O0.box := rfl
theorem sourceP768L28868S7O0 : source (768,28868,7,0) = some P768L28868S7O0.box := rfl
theorem sourceP768L28868S8O0 : source (768,28868,8,0) = some P768L28868S8O0.box := rfl
theorem sourceP768L28870S2O0 : source (768,28870,2,0) = some P768L28870S2O0.box := rfl
theorem sourceP768L28870S4O0 : source (768,28870,4,0) = some P768L28870S4O0.box := rfl
theorem sourceP768L28870S5O0 : source (768,28870,5,0) = some P768L28870S5O0.box := rfl
theorem sourceP768L28870S11O0 : source (768,28870,11,0) = some P768L28870S11O0.box := rfl
theorem sourceP768L28870S12O0 : source (768,28870,12,0) = some P768L28870S12O0.box := rfl
theorem sourceP768L28871S12O0 : source (768,28871,12,0) = some P768L28871S12O0.box := rfl
theorem sourceP768L28871S13O0 : source (768,28871,13,0) = some P768L28871S13O0.box := rfl
theorem sourceP768L28875S1O0 : source (768,28875,1,0) = some P768L28875S1O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,28867,6,0) ∨ k = (768,28867,7,0) ∨ k = (768,28867,8,0) ∨ k = (768,28867,9,0) ∨ k = (768,28868,5,0) ∨ k = (768,28868,6,0) ∨ k = (768,28868,7,0) ∨ k = (768,28868,8,0) ∨ k = (768,28870,2,0) ∨ k = (768,28870,4,0) ∨ k = (768,28870,5,0) ∨ k = (768,28870,11,0) ∨ k = (768,28870,12,0) ∨ k = (768,28871,12,0) ∨ k = (768,28871,13,0) ∨ k = (768,28875,1,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L28867S6O0.box = b := Option.some.inj (sourceP768L28867S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0181.rowP768L28867S6O0 p w inside
  · subst k
    have same : P768L28867S7O0.box = b := Option.some.inj (sourceP768L28867S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0181.rowP768L28867S7O0 p w inside
  · subst k
    have same : P768L28867S8O0.box = b := Option.some.inj (sourceP768L28867S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0181.rowP768L28867S8O0 p w inside
  · subst k
    have same : P768L28867S9O0.box = b := Option.some.inj (sourceP768L28867S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0181.rowP768L28867S9O0 p w inside
  · subst k
    have same : P768L28868S5O0.box = b := Option.some.inj (sourceP768L28868S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0181.rowP768L28868S5O0 p w inside
  · subst k
    have same : P768L28868S6O0.box = b := Option.some.inj (sourceP768L28868S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0181.rowP768L28868S6O0 p w inside
  · subst k
    have same : P768L28868S7O0.box = b := Option.some.inj (sourceP768L28868S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0181.rowP768L28868S7O0 p w inside
  · subst k
    have same : P768L28868S8O0.box = b := Option.some.inj (sourceP768L28868S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0181.rowP768L28868S8O0 p w inside
  · subst k
    have same : P768L28870S2O0.box = b := Option.some.inj (sourceP768L28870S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0181.rowP768L28870S2O0 p w inside
  · subst k
    have same : P768L28870S4O0.box = b := Option.some.inj (sourceP768L28870S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0181.rowP768L28870S4O0 p w inside
  · subst k
    have same : P768L28870S5O0.box = b := Option.some.inj (sourceP768L28870S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0181.rowP768L28870S5O0 p w inside
  · subst k
    have same : P768L28870S11O0.box = b := Option.some.inj (sourceP768L28870S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0181.rowP768L28870S11O0 p w inside
  · subst k
    have same : P768L28870S12O0.box = b := Option.some.inj (sourceP768L28870S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0181.rowP768L28870S12O0 p w inside
  · subst k
    have same : P768L28871S12O0.box = b := Option.some.inj (sourceP768L28871S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0181.rowP768L28871S12O0 p w inside
  · subst k
    have same : P768L28871S13O0.box = b := Option.some.inj (sourceP768L28871S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0181.rowP768L28871S13O0 p w inside
  · subst k
    have same : P768L28875S1O0.box = b := Option.some.inj (sourceP768L28875S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0181.rowP768L28875S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0181
