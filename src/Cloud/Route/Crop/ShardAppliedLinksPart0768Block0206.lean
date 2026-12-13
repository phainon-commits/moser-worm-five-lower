import Cloud.Route.Crop.AppliedLinksPart0768Block0206
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0206
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,29799,17,0),P768L29799S17O0.box),((768,29799,18,0),P768L29799S18O0.box),((768,29810,0,0),P768L29810S0O0.box),((768,29813,15,0),P768L29813S15O0.box),((768,29816,1,0),P768L29816S1O0.box),((768,29816,7,0),P768L29816S7O0.box),((768,29816,12,0),P768L29816S12O0.box),((768,29816,13,0),P768L29816S13O0.box),((768,29816,14,0),P768L29816S14O0.box),((768,29816,15,0),P768L29816S15O0.box),((768,29816,20,0),P768L29816S20O0.box),((768,29816,21,0),P768L29816S21O0.box),((768,29817,10,0),P768L29817S10O0.box),((768,29817,12,0),P768L29817S12O0.box),((768,29817,13,0),P768L29817S13O0.box),((768,29817,17,0),P768L29817S17O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L29799S17O0 : source (768,29799,17,0) = some P768L29799S17O0.box := rfl
theorem sourceP768L29799S18O0 : source (768,29799,18,0) = some P768L29799S18O0.box := rfl
theorem sourceP768L29810S0O0 : source (768,29810,0,0) = some P768L29810S0O0.box := rfl
theorem sourceP768L29813S15O0 : source (768,29813,15,0) = some P768L29813S15O0.box := rfl
theorem sourceP768L29816S1O0 : source (768,29816,1,0) = some P768L29816S1O0.box := rfl
theorem sourceP768L29816S7O0 : source (768,29816,7,0) = some P768L29816S7O0.box := rfl
theorem sourceP768L29816S12O0 : source (768,29816,12,0) = some P768L29816S12O0.box := rfl
theorem sourceP768L29816S13O0 : source (768,29816,13,0) = some P768L29816S13O0.box := rfl
theorem sourceP768L29816S14O0 : source (768,29816,14,0) = some P768L29816S14O0.box := rfl
theorem sourceP768L29816S15O0 : source (768,29816,15,0) = some P768L29816S15O0.box := rfl
theorem sourceP768L29816S20O0 : source (768,29816,20,0) = some P768L29816S20O0.box := rfl
theorem sourceP768L29816S21O0 : source (768,29816,21,0) = some P768L29816S21O0.box := rfl
theorem sourceP768L29817S10O0 : source (768,29817,10,0) = some P768L29817S10O0.box := rfl
theorem sourceP768L29817S12O0 : source (768,29817,12,0) = some P768L29817S12O0.box := rfl
theorem sourceP768L29817S13O0 : source (768,29817,13,0) = some P768L29817S13O0.box := rfl
theorem sourceP768L29817S17O0 : source (768,29817,17,0) = some P768L29817S17O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,29799,17,0) ∨ k = (768,29799,18,0) ∨ k = (768,29810,0,0) ∨ k = (768,29813,15,0) ∨ k = (768,29816,1,0) ∨ k = (768,29816,7,0) ∨ k = (768,29816,12,0) ∨ k = (768,29816,13,0) ∨ k = (768,29816,14,0) ∨ k = (768,29816,15,0) ∨ k = (768,29816,20,0) ∨ k = (768,29816,21,0) ∨ k = (768,29817,10,0) ∨ k = (768,29817,12,0) ∨ k = (768,29817,13,0) ∨ k = (768,29817,17,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L29799S17O0.box = b := Option.some.inj (sourceP768L29799S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0206.rowP768L29799S17O0 p w inside
  · subst k
    have same : P768L29799S18O0.box = b := Option.some.inj (sourceP768L29799S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0206.rowP768L29799S18O0 p w inside
  · subst k
    have same : P768L29810S0O0.box = b := Option.some.inj (sourceP768L29810S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0206.rowP768L29810S0O0 p w inside
  · subst k
    have same : P768L29813S15O0.box = b := Option.some.inj (sourceP768L29813S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0206.rowP768L29813S15O0 p w inside
  · subst k
    have same : P768L29816S1O0.box = b := Option.some.inj (sourceP768L29816S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0206.rowP768L29816S1O0 p w inside
  · subst k
    have same : P768L29816S7O0.box = b := Option.some.inj (sourceP768L29816S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0206.rowP768L29816S7O0 p w inside
  · subst k
    have same : P768L29816S12O0.box = b := Option.some.inj (sourceP768L29816S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0206.rowP768L29816S12O0 p w inside
  · subst k
    have same : P768L29816S13O0.box = b := Option.some.inj (sourceP768L29816S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0206.rowP768L29816S13O0 p w inside
  · subst k
    have same : P768L29816S14O0.box = b := Option.some.inj (sourceP768L29816S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0206.rowP768L29816S14O0 p w inside
  · subst k
    have same : P768L29816S15O0.box = b := Option.some.inj (sourceP768L29816S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0206.rowP768L29816S15O0 p w inside
  · subst k
    have same : P768L29816S20O0.box = b := Option.some.inj (sourceP768L29816S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0206.rowP768L29816S20O0 p w inside
  · subst k
    have same : P768L29816S21O0.box = b := Option.some.inj (sourceP768L29816S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0206.rowP768L29816S21O0 p w inside
  · subst k
    have same : P768L29817S10O0.box = b := Option.some.inj (sourceP768L29817S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0206.rowP768L29817S10O0 p w inside
  · subst k
    have same : P768L29817S12O0.box = b := Option.some.inj (sourceP768L29817S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0206.rowP768L29817S12O0 p w inside
  · subst k
    have same : P768L29817S13O0.box = b := Option.some.inj (sourceP768L29817S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0206.rowP768L29817S13O0 p w inside
  · subst k
    have same : P768L29817S17O0.box = b := Option.some.inj (sourceP768L29817S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0206.rowP768L29817S17O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0206
