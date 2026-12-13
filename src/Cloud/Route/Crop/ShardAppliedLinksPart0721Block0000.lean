import Cloud.Route.Crop.AppliedLinksPart0721Block0000
import Cloud.Route.SparseInteger
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0721Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((721,10,0,0),P721L10S0O0.box),((721,10,1,0),P721L10S1O0.box),((721,10,2,0),P721L10S2O0.box),((721,10,3,0),P721L10S3O0.box),((721,10,4,0),P721L10S4O0.box),((721,10,5,0),P721L10S5O0.box),((721,56,0,0),P721L56S0O0.box),((721,56,1,0),P721L56S1O0.box),((721,56,2,0),P721L56S2O0.box),((721,56,3,0),P721L56S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP721L10S0O0 : source (721,10,0,0) = some P721L10S0O0.box := rfl
theorem sourceP721L10S1O0 : source (721,10,1,0) = some P721L10S1O0.box := rfl
theorem sourceP721L10S2O0 : source (721,10,2,0) = some P721L10S2O0.box := rfl
theorem sourceP721L10S3O0 : source (721,10,3,0) = some P721L10S3O0.box := rfl
theorem sourceP721L10S4O0 : source (721,10,4,0) = some P721L10S4O0.box := rfl
theorem sourceP721L10S5O0 : source (721,10,5,0) = some P721L10S5O0.box := rfl
theorem sourceP721L56S0O0 : source (721,56,0,0) = some P721L56S0O0.box := rfl
theorem sourceP721L56S1O0 : source (721,56,1,0) = some P721L56S1O0.box := rfl
theorem sourceP721L56S2O0 : source (721,56,2,0) = some P721L56S2O0.box := rfl
theorem sourceP721L56S3O0 : source (721,56,3,0) = some P721L56S3O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (721,10,0,0) ∨ k = (721,10,1,0) ∨ k = (721,10,2,0) ∨ k = (721,10,3,0) ∨ k = (721,10,4,0) ∨ k = (721,10,5,0) ∨ k = (721,56,0,0) ∨ k = (721,56,1,0) ∨ k = (721,56,2,0) ∨ k = (721,56,3,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0721.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · subst k
    have same : P721L10S0O0.box = b := Option.some.inj (sourceP721L10S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0721Block0000.rowP721L10S0O0 p w inside
  · subst k
    have same : P721L10S1O0.box = b := Option.some.inj (sourceP721L10S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0721Block0000.rowP721L10S1O0 p w inside
  · subst k
    have same : P721L10S2O0.box = b := Option.some.inj (sourceP721L10S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0721Block0000.rowP721L10S2O0 p w inside
  · subst k
    have same : P721L10S3O0.box = b := Option.some.inj (sourceP721L10S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0721Block0000.rowP721L10S3O0 p w inside
  · subst k
    have same : P721L10S4O0.box = b := Option.some.inj (sourceP721L10S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0721Block0000.rowP721L10S4O0 p w inside
  · subst k
    have same : P721L10S5O0.box = b := Option.some.inj (sourceP721L10S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0721Block0000.rowP721L10S5O0 p w inside
  · subst k
    have same : P721L56S0O0.box = b := Option.some.inj (sourceP721L56S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0721Block0000.rowP721L56S0O0 p w inside
  · subst k
    have same : P721L56S1O0.box = b := Option.some.inj (sourceP721L56S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0721Block0000.rowP721L56S1O0 p w inside
  · subst k
    have same : P721L56S2O0.box = b := Option.some.inj (sourceP721L56S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0721Block0000.rowP721L56S2O0 p w inside
  · subst k
    have same : P721L56S3O0.box = b := Option.some.inj (sourceP721L56S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0721Block0000.rowP721L56S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0721Block0000
