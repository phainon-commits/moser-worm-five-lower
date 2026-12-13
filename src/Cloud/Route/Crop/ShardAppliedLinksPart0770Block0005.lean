import Cloud.Route.Crop.AppliedLinksPart0770Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0770Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((770,3065,0,0),P770L3065S0O0.box),((770,3065,1,0),P770L3065S1O0.box),((770,3072,0,0),P770L3072S0O0.box),((770,3072,1,0),P770L3072S1O0.box),((770,3072,2,0),P770L3072S2O0.box),((770,3072,3,0),P770L3072S3O0.box),((770,3072,7,0),P770L3072S7O0.box),((770,3072,12,0),P770L3072S12O0.box),((770,3072,13,0),P770L3072S13O0.box),((770,3085,0,0),P770L3085S0O0.box),((770,3085,1,0),P770L3085S1O0.box),((770,3085,2,0),P770L3085S2O0.box),((770,3085,3,0),P770L3085S3O0.box),((770,3085,4,0),P770L3085S4O0.box),((770,3085,5,0),P770L3085S5O0.box),((770,3085,6,0),P770L3085S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP770L3065S0O0 : source (770,3065,0,0) = some P770L3065S0O0.box := rfl
theorem sourceP770L3065S1O0 : source (770,3065,1,0) = some P770L3065S1O0.box := rfl
theorem sourceP770L3072S0O0 : source (770,3072,0,0) = some P770L3072S0O0.box := rfl
theorem sourceP770L3072S1O0 : source (770,3072,1,0) = some P770L3072S1O0.box := rfl
theorem sourceP770L3072S2O0 : source (770,3072,2,0) = some P770L3072S2O0.box := rfl
theorem sourceP770L3072S3O0 : source (770,3072,3,0) = some P770L3072S3O0.box := rfl
theorem sourceP770L3072S7O0 : source (770,3072,7,0) = some P770L3072S7O0.box := rfl
theorem sourceP770L3072S12O0 : source (770,3072,12,0) = some P770L3072S12O0.box := rfl
theorem sourceP770L3072S13O0 : source (770,3072,13,0) = some P770L3072S13O0.box := rfl
theorem sourceP770L3085S0O0 : source (770,3085,0,0) = some P770L3085S0O0.box := rfl
theorem sourceP770L3085S1O0 : source (770,3085,1,0) = some P770L3085S1O0.box := rfl
theorem sourceP770L3085S2O0 : source (770,3085,2,0) = some P770L3085S2O0.box := rfl
theorem sourceP770L3085S3O0 : source (770,3085,3,0) = some P770L3085S3O0.box := rfl
theorem sourceP770L3085S4O0 : source (770,3085,4,0) = some P770L3085S4O0.box := rfl
theorem sourceP770L3085S5O0 : source (770,3085,5,0) = some P770L3085S5O0.box := rfl
theorem sourceP770L3085S6O0 : source (770,3085,6,0) = some P770L3085S6O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (770,3065,0,0) ∨ k = (770,3065,1,0) ∨ k = (770,3072,0,0) ∨ k = (770,3072,1,0) ∨ k = (770,3072,2,0) ∨ k = (770,3072,3,0) ∨ k = (770,3072,7,0) ∨ k = (770,3072,12,0) ∨ k = (770,3072,13,0) ∨ k = (770,3085,0,0) ∨ k = (770,3085,1,0) ∨ k = (770,3085,2,0) ∨ k = (770,3085,3,0) ∨ k = (770,3085,4,0) ∨ k = (770,3085,5,0) ∨ k = (770,3085,6,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0770.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P770L3065S0O0.box = b := Option.some.inj (sourceP770L3065S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0005.rowP770L3065S0O0 p w inside
  · subst k
    have same : P770L3065S1O0.box = b := Option.some.inj (sourceP770L3065S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0005.rowP770L3065S1O0 p w inside
  · subst k
    have same : P770L3072S0O0.box = b := Option.some.inj (sourceP770L3072S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0005.rowP770L3072S0O0 p w inside
  · subst k
    have same : P770L3072S1O0.box = b := Option.some.inj (sourceP770L3072S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0005.rowP770L3072S1O0 p w inside
  · subst k
    have same : P770L3072S2O0.box = b := Option.some.inj (sourceP770L3072S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0005.rowP770L3072S2O0 p w inside
  · subst k
    have same : P770L3072S3O0.box = b := Option.some.inj (sourceP770L3072S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0005.rowP770L3072S3O0 p w inside
  · subst k
    have same : P770L3072S7O0.box = b := Option.some.inj (sourceP770L3072S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0005.rowP770L3072S7O0 p w inside
  · subst k
    have same : P770L3072S12O0.box = b := Option.some.inj (sourceP770L3072S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0005.rowP770L3072S12O0 p w inside
  · subst k
    have same : P770L3072S13O0.box = b := Option.some.inj (sourceP770L3072S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0005.rowP770L3072S13O0 p w inside
  · subst k
    have same : P770L3085S0O0.box = b := Option.some.inj (sourceP770L3085S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0005.rowP770L3085S0O0 p w inside
  · subst k
    have same : P770L3085S1O0.box = b := Option.some.inj (sourceP770L3085S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0005.rowP770L3085S1O0 p w inside
  · subst k
    have same : P770L3085S2O0.box = b := Option.some.inj (sourceP770L3085S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0005.rowP770L3085S2O0 p w inside
  · subst k
    have same : P770L3085S3O0.box = b := Option.some.inj (sourceP770L3085S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0005.rowP770L3085S3O0 p w inside
  · subst k
    have same : P770L3085S4O0.box = b := Option.some.inj (sourceP770L3085S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0005.rowP770L3085S4O0 p w inside
  · subst k
    have same : P770L3085S5O0.box = b := Option.some.inj (sourceP770L3085S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0005.rowP770L3085S5O0 p w inside
  · subst k
    have same : P770L3085S6O0.box = b := Option.some.inj (sourceP770L3085S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0005.rowP770L3085S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0770Block0005
