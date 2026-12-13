import Cloud.Route.Crop.AppliedLinksPart0193Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0193Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((193,182,0,0),P193L182S0O0.box),((193,182,4,0),P193L182S4O0.box),((193,188,0,0),P193L188S0O0.box),((193,337,0,0),P193L337S0O0.box),((193,337,1,0),P193L337S1O0.box),((193,337,2,0),P193L337S2O0.box),((193,337,6,0),P193L337S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP193L182S0O0 : source (193,182,0,0) = some P193L182S0O0.box := rfl
theorem sourceP193L182S4O0 : source (193,182,4,0) = some P193L182S4O0.box := rfl
theorem sourceP193L188S0O0 : source (193,188,0,0) = some P193L188S0O0.box := rfl
theorem sourceP193L337S0O0 : source (193,337,0,0) = some P193L337S0O0.box := rfl
theorem sourceP193L337S1O0 : source (193,337,1,0) = some P193L337S1O0.box := rfl
theorem sourceP193L337S2O0 : source (193,337,2,0) = some P193L337S2O0.box := rfl
theorem sourceP193L337S6O0 : source (193,337,6,0) = some P193L337S6O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (193,182,0,0) ∨ k = (193,182,4,0) ∨ k = (193,188,0,0) ∨ k = (193,337,0,0) ∨ k = (193,337,1,0) ∨ k = (193,337,2,0) ∨ k = (193,337,6,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0193.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · subst k
    have same : P193L182S0O0.box = b := Option.some.inj (sourceP193L182S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0193Block0000.rowP193L182S0O0 p w inside
  · subst k
    have same : P193L182S4O0.box = b := Option.some.inj (sourceP193L182S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0193Block0000.rowP193L182S4O0 p w inside
  · subst k
    have same : P193L188S0O0.box = b := Option.some.inj (sourceP193L188S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0193Block0000.rowP193L188S0O0 p w inside
  · subst k
    have same : P193L337S0O0.box = b := Option.some.inj (sourceP193L337S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0193Block0000.rowP193L337S0O0 p w inside
  · subst k
    have same : P193L337S1O0.box = b := Option.some.inj (sourceP193L337S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0193Block0000.rowP193L337S1O0 p w inside
  · subst k
    have same : P193L337S2O0.box = b := Option.some.inj (sourceP193L337S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0193Block0000.rowP193L337S2O0 p w inside
  · subst k
    have same : P193L337S6O0.box = b := Option.some.inj (sourceP193L337S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0193Block0000.rowP193L337S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0193Block0000
