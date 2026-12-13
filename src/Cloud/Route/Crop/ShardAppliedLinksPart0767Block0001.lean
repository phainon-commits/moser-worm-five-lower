import Cloud.Route.Crop.AppliedLinksPart0767Block0001
import Cloud.Route.SparseInteger
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0767Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((767,260,16,0),P767L260S16O0.box),((767,260,17,0),P767L260S17O0.box),((767,260,18,0),P767L260S18O0.box),((767,372,0,0),P767L372S0O0.box),((767,372,1,0),P767L372S1O0.box),((767,372,2,0),P767L372S2O0.box),((767,372,3,0),P767L372S3O0.box),((767,372,4,0),P767L372S4O0.box),((767,372,5,0),P767L372S5O0.box),((767,372,6,0),P767L372S6O0.box),((767,372,7,0),P767L372S7O0.box),((767,372,8,0),P767L372S8O0.box),((767,372,9,0),P767L372S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP767L260S16O0 : source (767,260,16,0) = some P767L260S16O0.box := rfl
theorem sourceP767L260S17O0 : source (767,260,17,0) = some P767L260S17O0.box := rfl
theorem sourceP767L260S18O0 : source (767,260,18,0) = some P767L260S18O0.box := rfl
theorem sourceP767L372S0O0 : source (767,372,0,0) = some P767L372S0O0.box := rfl
theorem sourceP767L372S1O0 : source (767,372,1,0) = some P767L372S1O0.box := rfl
theorem sourceP767L372S2O0 : source (767,372,2,0) = some P767L372S2O0.box := rfl
theorem sourceP767L372S3O0 : source (767,372,3,0) = some P767L372S3O0.box := rfl
theorem sourceP767L372S4O0 : source (767,372,4,0) = some P767L372S4O0.box := rfl
theorem sourceP767L372S5O0 : source (767,372,5,0) = some P767L372S5O0.box := rfl
theorem sourceP767L372S6O0 : source (767,372,6,0) = some P767L372S6O0.box := rfl
theorem sourceP767L372S7O0 : source (767,372,7,0) = some P767L372S7O0.box := rfl
theorem sourceP767L372S8O0 : source (767,372,8,0) = some P767L372S8O0.box := rfl
theorem sourceP767L372S9O0 : source (767,372,9,0) = some P767L372S9O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (767,260,16,0) ∨ k = (767,260,17,0) ∨ k = (767,260,18,0) ∨ k = (767,372,0,0) ∨ k = (767,372,1,0) ∨ k = (767,372,2,0) ∨ k = (767,372,3,0) ∨ k = (767,372,4,0) ∨ k = (767,372,5,0) ∨ k = (767,372,6,0) ∨ k = (767,372,7,0) ∨ k = (767,372,8,0) ∨ k = (767,372,9,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0767.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12
  · subst k
    have same : P767L260S16O0.box = b := Option.some.inj (sourceP767L260S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0767Block0001.rowP767L260S16O0 p w inside
  · subst k
    have same : P767L260S17O0.box = b := Option.some.inj (sourceP767L260S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0767Block0001.rowP767L260S17O0 p w inside
  · subst k
    have same : P767L260S18O0.box = b := Option.some.inj (sourceP767L260S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0767Block0001.rowP767L260S18O0 p w inside
  · subst k
    have same : P767L372S0O0.box = b := Option.some.inj (sourceP767L372S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0767Block0001.rowP767L372S0O0 p w inside
  · subst k
    have same : P767L372S1O0.box = b := Option.some.inj (sourceP767L372S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0767Block0001.rowP767L372S1O0 p w inside
  · subst k
    have same : P767L372S2O0.box = b := Option.some.inj (sourceP767L372S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0767Block0001.rowP767L372S2O0 p w inside
  · subst k
    have same : P767L372S3O0.box = b := Option.some.inj (sourceP767L372S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0767Block0001.rowP767L372S3O0 p w inside
  · subst k
    have same : P767L372S4O0.box = b := Option.some.inj (sourceP767L372S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0767Block0001.rowP767L372S4O0 p w inside
  · subst k
    have same : P767L372S5O0.box = b := Option.some.inj (sourceP767L372S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0767Block0001.rowP767L372S5O0 p w inside
  · subst k
    have same : P767L372S6O0.box = b := Option.some.inj (sourceP767L372S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0767Block0001.rowP767L372S6O0 p w inside
  · subst k
    have same : P767L372S7O0.box = b := Option.some.inj (sourceP767L372S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0767Block0001.rowP767L372S7O0 p w inside
  · subst k
    have same : P767L372S8O0.box = b := Option.some.inj (sourceP767L372S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0767Block0001.rowP767L372S8O0 p w inside
  · subst k
    have same : P767L372S9O0.box = b := Option.some.inj (sourceP767L372S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0767Block0001.rowP767L372S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0767Block0001
