import Cloud.Route.Crop.AppliedLinksPart0382Block0031
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0031
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,15257,10,0),P382L15257S10O0.box),((382,15257,11,0),P382L15257S11O0.box),((382,15258,1,0),P382L15258S1O0.box),((382,15258,4,0),P382L15258S4O0.box),((382,15258,5,0),P382L15258S5O0.box),((382,15258,6,0),P382L15258S6O0.box),((382,15258,7,0),P382L15258S7O0.box),((382,15283,2,0),P382L15283S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L15257S10O0 : source (382,15257,10,0) = some P382L15257S10O0.box := rfl
theorem sourceP382L15257S11O0 : source (382,15257,11,0) = some P382L15257S11O0.box := rfl
theorem sourceP382L15258S1O0 : source (382,15258,1,0) = some P382L15258S1O0.box := rfl
theorem sourceP382L15258S4O0 : source (382,15258,4,0) = some P382L15258S4O0.box := rfl
theorem sourceP382L15258S5O0 : source (382,15258,5,0) = some P382L15258S5O0.box := rfl
theorem sourceP382L15258S6O0 : source (382,15258,6,0) = some P382L15258S6O0.box := rfl
theorem sourceP382L15258S7O0 : source (382,15258,7,0) = some P382L15258S7O0.box := rfl
theorem sourceP382L15283S2O0 : source (382,15283,2,0) = some P382L15283S2O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,15257,10,0) ∨ k = (382,15257,11,0) ∨ k = (382,15258,1,0) ∨ k = (382,15258,4,0) ∨ k = (382,15258,5,0) ∨ k = (382,15258,6,0) ∨ k = (382,15258,7,0) ∨ k = (382,15283,2,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · subst k
    have same : P382L15257S10O0.box = b := Option.some.inj (sourceP382L15257S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0031.rowP382L15257S10O0 p w inside
  · subst k
    have same : P382L15257S11O0.box = b := Option.some.inj (sourceP382L15257S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0031.rowP382L15257S11O0 p w inside
  · subst k
    have same : P382L15258S1O0.box = b := Option.some.inj (sourceP382L15258S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0031.rowP382L15258S1O0 p w inside
  · subst k
    have same : P382L15258S4O0.box = b := Option.some.inj (sourceP382L15258S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0031.rowP382L15258S4O0 p w inside
  · subst k
    have same : P382L15258S5O0.box = b := Option.some.inj (sourceP382L15258S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0031.rowP382L15258S5O0 p w inside
  · subst k
    have same : P382L15258S6O0.box = b := Option.some.inj (sourceP382L15258S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0031.rowP382L15258S6O0 p w inside
  · subst k
    have same : P382L15258S7O0.box = b := Option.some.inj (sourceP382L15258S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0031.rowP382L15258S7O0 p w inside
  · subst k
    have same : P382L15283S2O0.box = b := Option.some.inj (sourceP382L15283S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0031.rowP382L15283S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0031
