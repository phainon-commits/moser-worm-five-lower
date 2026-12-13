import Cloud.Route.Crop.AppliedLinksPart0256Block0026
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0026
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,10227,6,0),P256L10227S6O0.box),((256,10227,7,0),P256L10227S7O0.box),((256,10227,9,0),P256L10227S9O0.box),((256,10227,10,0),P256L10227S10O0.box),((256,10227,11,0),P256L10227S11O0.box),((256,10227,13,0),P256L10227S13O0.box),((256,10227,14,0),P256L10227S14O0.box),((256,10227,15,0),P256L10227S15O0.box),((256,10227,16,0),P256L10227S16O0.box),((256,10227,17,0),P256L10227S17O0.box),((256,10227,18,0),P256L10227S18O0.box),((256,10227,20,0),P256L10227S20O0.box),((256,10227,21,0),P256L10227S21O0.box),((256,10227,23,0),P256L10227S23O0.box),((256,10227,24,0),P256L10227S24O0.box),((256,10227,25,0),P256L10227S25O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L10227S6O0 : source (256,10227,6,0) = some P256L10227S6O0.box := rfl
theorem sourceP256L10227S7O0 : source (256,10227,7,0) = some P256L10227S7O0.box := rfl
theorem sourceP256L10227S9O0 : source (256,10227,9,0) = some P256L10227S9O0.box := rfl
theorem sourceP256L10227S10O0 : source (256,10227,10,0) = some P256L10227S10O0.box := rfl
theorem sourceP256L10227S11O0 : source (256,10227,11,0) = some P256L10227S11O0.box := rfl
theorem sourceP256L10227S13O0 : source (256,10227,13,0) = some P256L10227S13O0.box := rfl
theorem sourceP256L10227S14O0 : source (256,10227,14,0) = some P256L10227S14O0.box := rfl
theorem sourceP256L10227S15O0 : source (256,10227,15,0) = some P256L10227S15O0.box := rfl
theorem sourceP256L10227S16O0 : source (256,10227,16,0) = some P256L10227S16O0.box := rfl
theorem sourceP256L10227S17O0 : source (256,10227,17,0) = some P256L10227S17O0.box := rfl
theorem sourceP256L10227S18O0 : source (256,10227,18,0) = some P256L10227S18O0.box := rfl
theorem sourceP256L10227S20O0 : source (256,10227,20,0) = some P256L10227S20O0.box := rfl
theorem sourceP256L10227S21O0 : source (256,10227,21,0) = some P256L10227S21O0.box := rfl
theorem sourceP256L10227S23O0 : source (256,10227,23,0) = some P256L10227S23O0.box := rfl
theorem sourceP256L10227S24O0 : source (256,10227,24,0) = some P256L10227S24O0.box := rfl
theorem sourceP256L10227S25O0 : source (256,10227,25,0) = some P256L10227S25O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,10227,6,0) ∨ k = (256,10227,7,0) ∨ k = (256,10227,9,0) ∨ k = (256,10227,10,0) ∨ k = (256,10227,11,0) ∨ k = (256,10227,13,0) ∨ k = (256,10227,14,0) ∨ k = (256,10227,15,0) ∨ k = (256,10227,16,0) ∨ k = (256,10227,17,0) ∨ k = (256,10227,18,0) ∨ k = (256,10227,20,0) ∨ k = (256,10227,21,0) ∨ k = (256,10227,23,0) ∨ k = (256,10227,24,0) ∨ k = (256,10227,25,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L10227S6O0.box = b := Option.some.inj (sourceP256L10227S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0026.rowP256L10227S6O0 p w inside
  · subst k
    have same : P256L10227S7O0.box = b := Option.some.inj (sourceP256L10227S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0026.rowP256L10227S7O0 p w inside
  · subst k
    have same : P256L10227S9O0.box = b := Option.some.inj (sourceP256L10227S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0026.rowP256L10227S9O0 p w inside
  · subst k
    have same : P256L10227S10O0.box = b := Option.some.inj (sourceP256L10227S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0026.rowP256L10227S10O0 p w inside
  · subst k
    have same : P256L10227S11O0.box = b := Option.some.inj (sourceP256L10227S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0026.rowP256L10227S11O0 p w inside
  · subst k
    have same : P256L10227S13O0.box = b := Option.some.inj (sourceP256L10227S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0026.rowP256L10227S13O0 p w inside
  · subst k
    have same : P256L10227S14O0.box = b := Option.some.inj (sourceP256L10227S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0026.rowP256L10227S14O0 p w inside
  · subst k
    have same : P256L10227S15O0.box = b := Option.some.inj (sourceP256L10227S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0026.rowP256L10227S15O0 p w inside
  · subst k
    have same : P256L10227S16O0.box = b := Option.some.inj (sourceP256L10227S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0026.rowP256L10227S16O0 p w inside
  · subst k
    have same : P256L10227S17O0.box = b := Option.some.inj (sourceP256L10227S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0026.rowP256L10227S17O0 p w inside
  · subst k
    have same : P256L10227S18O0.box = b := Option.some.inj (sourceP256L10227S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0026.rowP256L10227S18O0 p w inside
  · subst k
    have same : P256L10227S20O0.box = b := Option.some.inj (sourceP256L10227S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0026.rowP256L10227S20O0 p w inside
  · subst k
    have same : P256L10227S21O0.box = b := Option.some.inj (sourceP256L10227S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0026.rowP256L10227S21O0 p w inside
  · subst k
    have same : P256L10227S23O0.box = b := Option.some.inj (sourceP256L10227S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0026.rowP256L10227S23O0 p w inside
  · subst k
    have same : P256L10227S24O0.box = b := Option.some.inj (sourceP256L10227S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0026.rowP256L10227S24O0 p w inside
  · subst k
    have same : P256L10227S25O0.box = b := Option.some.inj (sourceP256L10227S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0026.rowP256L10227S25O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0026
