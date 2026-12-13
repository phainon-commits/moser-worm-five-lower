import Cloud.Route.Crop.AppliedLinksPart0531Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0531Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((531,196,0,0),P531L196S0O0.box),((531,214,0,0),P531L214S0O0.box),((531,228,0,0),P531L228S0O0.box),((531,238,0,0),P531L238S0O0.box),((531,241,0,0),P531L241S0O0.box),((531,241,1,0),P531L241S1O0.box),((531,245,0,0),P531L245S0O0.box),((531,334,0,0),P531L334S0O0.box),((531,352,2,0),P531L352S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP531L196S0O0 : source (531,196,0,0) = some P531L196S0O0.box := rfl
theorem sourceP531L214S0O0 : source (531,214,0,0) = some P531L214S0O0.box := rfl
theorem sourceP531L228S0O0 : source (531,228,0,0) = some P531L228S0O0.box := rfl
theorem sourceP531L238S0O0 : source (531,238,0,0) = some P531L238S0O0.box := rfl
theorem sourceP531L241S0O0 : source (531,241,0,0) = some P531L241S0O0.box := rfl
theorem sourceP531L241S1O0 : source (531,241,1,0) = some P531L241S1O0.box := rfl
theorem sourceP531L245S0O0 : source (531,245,0,0) = some P531L245S0O0.box := rfl
theorem sourceP531L334S0O0 : source (531,334,0,0) = some P531L334S0O0.box := rfl
theorem sourceP531L352S2O0 : source (531,352,2,0) = some P531L352S2O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (531,196,0,0) ∨ k = (531,214,0,0) ∨ k = (531,228,0,0) ∨ k = (531,238,0,0) ∨ k = (531,241,0,0) ∨ k = (531,241,1,0) ∨ k = (531,245,0,0) ∨ k = (531,334,0,0) ∨ k = (531,352,2,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0531.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · subst k
    have same : P531L196S0O0.box = b := Option.some.inj (sourceP531L196S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0531Block0000.rowP531L196S0O0 p w inside
  · subst k
    have same : P531L214S0O0.box = b := Option.some.inj (sourceP531L214S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0531Block0000.rowP531L214S0O0 p w inside
  · subst k
    have same : P531L228S0O0.box = b := Option.some.inj (sourceP531L228S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0531Block0000.rowP531L228S0O0 p w inside
  · subst k
    have same : P531L238S0O0.box = b := Option.some.inj (sourceP531L238S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0531Block0000.rowP531L238S0O0 p w inside
  · subst k
    have same : P531L241S0O0.box = b := Option.some.inj (sourceP531L241S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0531Block0000.rowP531L241S0O0 p w inside
  · subst k
    have same : P531L241S1O0.box = b := Option.some.inj (sourceP531L241S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0531Block0000.rowP531L241S1O0 p w inside
  · subst k
    have same : P531L245S0O0.box = b := Option.some.inj (sourceP531L245S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0531Block0000.rowP531L245S0O0 p w inside
  · subst k
    have same : P531L334S0O0.box = b := Option.some.inj (sourceP531L334S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0531Block0000.rowP531L334S0O0 p w inside
  · subst k
    have same : P531L352S2O0.box = b := Option.some.inj (sourceP531L352S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0531Block0000.rowP531L352S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0531Block0000
