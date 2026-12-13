import Cloud.Route.Crop.AppliedLinksPart0753Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0753Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((753,403,4,0),P753L403S4O0.box),((753,403,9,0),P753L403S9O0.box),((753,403,10,0),P753L403S10O0.box),((753,403,11,0),P753L403S11O0.box),((753,403,12,0),P753L403S12O0.box),((753,403,13,0),P753L403S13O0.box),((753,403,14,0),P753L403S14O0.box),((753,403,15,0),P753L403S15O0.box),((753,403,16,0),P753L403S16O0.box),((753,403,20,0),P753L403S20O0.box),((753,422,0,0),P753L422S0O0.box),((753,422,1,0),P753L422S1O0.box),((753,422,2,0),P753L422S2O0.box),((753,426,0,0),P753L426S0O0.box),((753,426,1,0),P753L426S1O0.box),((753,426,3,0),P753L426S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP753L403S4O0 : source (753,403,4,0) = some P753L403S4O0.box := rfl
theorem sourceP753L403S9O0 : source (753,403,9,0) = some P753L403S9O0.box := rfl
theorem sourceP753L403S10O0 : source (753,403,10,0) = some P753L403S10O0.box := rfl
theorem sourceP753L403S11O0 : source (753,403,11,0) = some P753L403S11O0.box := rfl
theorem sourceP753L403S12O0 : source (753,403,12,0) = some P753L403S12O0.box := rfl
theorem sourceP753L403S13O0 : source (753,403,13,0) = some P753L403S13O0.box := rfl
theorem sourceP753L403S14O0 : source (753,403,14,0) = some P753L403S14O0.box := rfl
theorem sourceP753L403S15O0 : source (753,403,15,0) = some P753L403S15O0.box := rfl
theorem sourceP753L403S16O0 : source (753,403,16,0) = some P753L403S16O0.box := rfl
theorem sourceP753L403S20O0 : source (753,403,20,0) = some P753L403S20O0.box := rfl
theorem sourceP753L422S0O0 : source (753,422,0,0) = some P753L422S0O0.box := rfl
theorem sourceP753L422S1O0 : source (753,422,1,0) = some P753L422S1O0.box := rfl
theorem sourceP753L422S2O0 : source (753,422,2,0) = some P753L422S2O0.box := rfl
theorem sourceP753L426S0O0 : source (753,426,0,0) = some P753L426S0O0.box := rfl
theorem sourceP753L426S1O0 : source (753,426,1,0) = some P753L426S1O0.box := rfl
theorem sourceP753L426S3O0 : source (753,426,3,0) = some P753L426S3O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (753,403,4,0) ∨ k = (753,403,9,0) ∨ k = (753,403,10,0) ∨ k = (753,403,11,0) ∨ k = (753,403,12,0) ∨ k = (753,403,13,0) ∨ k = (753,403,14,0) ∨ k = (753,403,15,0) ∨ k = (753,403,16,0) ∨ k = (753,403,20,0) ∨ k = (753,422,0,0) ∨ k = (753,422,1,0) ∨ k = (753,422,2,0) ∨ k = (753,426,0,0) ∨ k = (753,426,1,0) ∨ k = (753,426,3,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0753.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P753L403S4O0.box = b := Option.some.inj (sourceP753L403S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0003.rowP753L403S4O0 p w inside
  · subst k
    have same : P753L403S9O0.box = b := Option.some.inj (sourceP753L403S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0003.rowP753L403S9O0 p w inside
  · subst k
    have same : P753L403S10O0.box = b := Option.some.inj (sourceP753L403S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0003.rowP753L403S10O0 p w inside
  · subst k
    have same : P753L403S11O0.box = b := Option.some.inj (sourceP753L403S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0003.rowP753L403S11O0 p w inside
  · subst k
    have same : P753L403S12O0.box = b := Option.some.inj (sourceP753L403S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0003.rowP753L403S12O0 p w inside
  · subst k
    have same : P753L403S13O0.box = b := Option.some.inj (sourceP753L403S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0003.rowP753L403S13O0 p w inside
  · subst k
    have same : P753L403S14O0.box = b := Option.some.inj (sourceP753L403S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0003.rowP753L403S14O0 p w inside
  · subst k
    have same : P753L403S15O0.box = b := Option.some.inj (sourceP753L403S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0003.rowP753L403S15O0 p w inside
  · subst k
    have same : P753L403S16O0.box = b := Option.some.inj (sourceP753L403S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0003.rowP753L403S16O0 p w inside
  · subst k
    have same : P753L403S20O0.box = b := Option.some.inj (sourceP753L403S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0003.rowP753L403S20O0 p w inside
  · subst k
    have same : P753L422S0O0.box = b := Option.some.inj (sourceP753L422S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0003.rowP753L422S0O0 p w inside
  · subst k
    have same : P753L422S1O0.box = b := Option.some.inj (sourceP753L422S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0003.rowP753L422S1O0 p w inside
  · subst k
    have same : P753L422S2O0.box = b := Option.some.inj (sourceP753L422S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0003.rowP753L422S2O0 p w inside
  · subst k
    have same : P753L426S0O0.box = b := Option.some.inj (sourceP753L426S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0003.rowP753L426S0O0 p w inside
  · subst k
    have same : P753L426S1O0.box = b := Option.some.inj (sourceP753L426S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0003.rowP753L426S1O0 p w inside
  · subst k
    have same : P753L426S3O0.box = b := Option.some.inj (sourceP753L426S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0003.rowP753L426S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0753Block0003
