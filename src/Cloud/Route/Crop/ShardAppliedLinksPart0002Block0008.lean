import Cloud.Route.Crop.AppliedLinksPart0002Block0008
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0002Block0008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((2,1740,5,0),P2L1740S5O0.box),((2,1740,6,0),P2L1740S6O0.box),((2,1741,0,0),P2L1741S0O0.box),((2,1741,1,0),P2L1741S1O0.box),((2,1741,4,0),P2L1741S4O0.box),((2,1756,1,0),P2L1756S1O0.box),((2,1756,2,0),P2L1756S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP2L1740S5O0 : source (2,1740,5,0) = some P2L1740S5O0.box := rfl
theorem sourceP2L1740S6O0 : source (2,1740,6,0) = some P2L1740S6O0.box := rfl
theorem sourceP2L1741S0O0 : source (2,1741,0,0) = some P2L1741S0O0.box := rfl
theorem sourceP2L1741S1O0 : source (2,1741,1,0) = some P2L1741S1O0.box := rfl
theorem sourceP2L1741S4O0 : source (2,1741,4,0) = some P2L1741S4O0.box := rfl
theorem sourceP2L1756S1O0 : source (2,1756,1,0) = some P2L1756S1O0.box := rfl
theorem sourceP2L1756S2O0 : source (2,1756,2,0) = some P2L1756S2O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (2,1740,5,0) ∨ k = (2,1740,6,0) ∨ k = (2,1741,0,0) ∨ k = (2,1741,1,0) ∨ k = (2,1741,4,0) ∨ k = (2,1756,1,0) ∨ k = (2,1756,2,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0002.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · subst k
    have same : P2L1740S5O0.box = b := Option.some.inj (sourceP2L1740S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0008.rowP2L1740S5O0 p w inside
  · subst k
    have same : P2L1740S6O0.box = b := Option.some.inj (sourceP2L1740S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0008.rowP2L1740S6O0 p w inside
  · subst k
    have same : P2L1741S0O0.box = b := Option.some.inj (sourceP2L1741S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0008.rowP2L1741S0O0 p w inside
  · subst k
    have same : P2L1741S1O0.box = b := Option.some.inj (sourceP2L1741S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0008.rowP2L1741S1O0 p w inside
  · subst k
    have same : P2L1741S4O0.box = b := Option.some.inj (sourceP2L1741S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0008.rowP2L1741S4O0 p w inside
  · subst k
    have same : P2L1756S1O0.box = b := Option.some.inj (sourceP2L1756S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0008.rowP2L1756S1O0 p w inside
  · subst k
    have same : P2L1756S2O0.box = b := Option.some.inj (sourceP2L1756S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0008.rowP2L1756S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0002Block0008
