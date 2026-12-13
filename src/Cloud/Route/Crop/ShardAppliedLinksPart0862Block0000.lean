import Cloud.Route.Crop.AppliedLinksPart0862Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0862Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((862,205,0,0),P862L205S0O0.box),((862,298,0,0),P862L298S0O0.box),((862,324,0,0),P862L324S0O0.box),((862,408,4,0),P862L408S4O0.box),((862,413,4,0),P862L413S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP862L205S0O0 : source (862,205,0,0) = some P862L205S0O0.box := rfl
theorem sourceP862L298S0O0 : source (862,298,0,0) = some P862L298S0O0.box := rfl
theorem sourceP862L324S0O0 : source (862,324,0,0) = some P862L324S0O0.box := rfl
theorem sourceP862L408S4O0 : source (862,408,4,0) = some P862L408S4O0.box := rfl
theorem sourceP862L413S4O0 : source (862,413,4,0) = some P862L413S4O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (862,205,0,0) ∨ k = (862,298,0,0) ∨ k = (862,324,0,0) ∨ k = (862,408,4,0) ∨ k = (862,413,4,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0862.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4
  · subst k
    have same : P862L205S0O0.box = b := Option.some.inj (sourceP862L205S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0862Block0000.rowP862L205S0O0 p w inside
  · subst k
    have same : P862L298S0O0.box = b := Option.some.inj (sourceP862L298S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0862Block0000.rowP862L298S0O0 p w inside
  · subst k
    have same : P862L324S0O0.box = b := Option.some.inj (sourceP862L324S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0862Block0000.rowP862L324S0O0 p w inside
  · subst k
    have same : P862L408S4O0.box = b := Option.some.inj (sourceP862L408S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0862Block0000.rowP862L408S4O0 p w inside
  · subst k
    have same : P862L413S4O0.box = b := Option.some.inj (sourceP862L413S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0862Block0000.rowP862L413S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0862Block0000
