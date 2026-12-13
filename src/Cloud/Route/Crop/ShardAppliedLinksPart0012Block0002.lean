import Cloud.Route.Crop.AppliedLinksPart0012Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0012Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((12,739,9,0),P12L739S9O0.box),((12,739,10,0),P12L739S10O0.box),((12,739,11,0),P12L739S11O0.box),((12,739,13,0),P12L739S13O0.box),((12,739,15,0),P12L739S15O0.box),((12,739,17,0),P12L739S17O0.box),((12,739,18,0),P12L739S18O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP12L739S9O0 : source (12,739,9,0) = some P12L739S9O0.box := rfl
theorem sourceP12L739S10O0 : source (12,739,10,0) = some P12L739S10O0.box := rfl
theorem sourceP12L739S11O0 : source (12,739,11,0) = some P12L739S11O0.box := rfl
theorem sourceP12L739S13O0 : source (12,739,13,0) = some P12L739S13O0.box := rfl
theorem sourceP12L739S15O0 : source (12,739,15,0) = some P12L739S15O0.box := rfl
theorem sourceP12L739S17O0 : source (12,739,17,0) = some P12L739S17O0.box := rfl
theorem sourceP12L739S18O0 : source (12,739,18,0) = some P12L739S18O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (12,739,9,0) ∨ k = (12,739,10,0) ∨ k = (12,739,11,0) ∨ k = (12,739,13,0) ∨ k = (12,739,15,0) ∨ k = (12,739,17,0) ∨ k = (12,739,18,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0012.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · subst k
    have same : P12L739S9O0.box = b := Option.some.inj (sourceP12L739S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0002.rowP12L739S9O0 p w inside
  · subst k
    have same : P12L739S10O0.box = b := Option.some.inj (sourceP12L739S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0002.rowP12L739S10O0 p w inside
  · subst k
    have same : P12L739S11O0.box = b := Option.some.inj (sourceP12L739S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0002.rowP12L739S11O0 p w inside
  · subst k
    have same : P12L739S13O0.box = b := Option.some.inj (sourceP12L739S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0002.rowP12L739S13O0 p w inside
  · subst k
    have same : P12L739S15O0.box = b := Option.some.inj (sourceP12L739S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0002.rowP12L739S15O0 p w inside
  · subst k
    have same : P12L739S17O0.box = b := Option.some.inj (sourceP12L739S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0002.rowP12L739S17O0 p w inside
  · subst k
    have same : P12L739S18O0.box = b := Option.some.inj (sourceP12L739S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0002.rowP12L739S18O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0012Block0002
