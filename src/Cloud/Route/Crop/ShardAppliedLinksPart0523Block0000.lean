import Cloud.Route.Crop.AppliedLinksPart0523Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0523Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((523,73,0,0),P523L73S0O0.box),((523,73,1,0),P523L73S1O0.box),((523,73,2,0),P523L73S2O0.box),((523,73,3,0),P523L73S3O0.box),((523,73,4,0),P523L73S4O0.box),((523,73,5,0),P523L73S5O0.box),((523,289,2,0),P523L289S2O0.box),((523,289,3,0),P523L289S3O0.box),((523,289,4,0),P523L289S4O0.box),((523,289,5,0),P523L289S5O0.box),((523,289,6,0),P523L289S6O0.box),((523,308,0,0),P523L308S0O0.box),((523,312,2,0),P523L312S2O0.box),((523,312,3,0),P523L312S3O0.box),((523,312,4,0),P523L312S4O0.box),((523,312,5,0),P523L312S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP523L73S0O0 : source (523,73,0,0) = some P523L73S0O0.box := rfl
theorem sourceP523L73S1O0 : source (523,73,1,0) = some P523L73S1O0.box := rfl
theorem sourceP523L73S2O0 : source (523,73,2,0) = some P523L73S2O0.box := rfl
theorem sourceP523L73S3O0 : source (523,73,3,0) = some P523L73S3O0.box := rfl
theorem sourceP523L73S4O0 : source (523,73,4,0) = some P523L73S4O0.box := rfl
theorem sourceP523L73S5O0 : source (523,73,5,0) = some P523L73S5O0.box := rfl
theorem sourceP523L289S2O0 : source (523,289,2,0) = some P523L289S2O0.box := rfl
theorem sourceP523L289S3O0 : source (523,289,3,0) = some P523L289S3O0.box := rfl
theorem sourceP523L289S4O0 : source (523,289,4,0) = some P523L289S4O0.box := rfl
theorem sourceP523L289S5O0 : source (523,289,5,0) = some P523L289S5O0.box := rfl
theorem sourceP523L289S6O0 : source (523,289,6,0) = some P523L289S6O0.box := rfl
theorem sourceP523L308S0O0 : source (523,308,0,0) = some P523L308S0O0.box := rfl
theorem sourceP523L312S2O0 : source (523,312,2,0) = some P523L312S2O0.box := rfl
theorem sourceP523L312S3O0 : source (523,312,3,0) = some P523L312S3O0.box := rfl
theorem sourceP523L312S4O0 : source (523,312,4,0) = some P523L312S4O0.box := rfl
theorem sourceP523L312S5O0 : source (523,312,5,0) = some P523L312S5O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (523,73,0,0) ∨ k = (523,73,1,0) ∨ k = (523,73,2,0) ∨ k = (523,73,3,0) ∨ k = (523,73,4,0) ∨ k = (523,73,5,0) ∨ k = (523,289,2,0) ∨ k = (523,289,3,0) ∨ k = (523,289,4,0) ∨ k = (523,289,5,0) ∨ k = (523,289,6,0) ∨ k = (523,308,0,0) ∨ k = (523,312,2,0) ∨ k = (523,312,3,0) ∨ k = (523,312,4,0) ∨ k = (523,312,5,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0523.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P523L73S0O0.box = b := Option.some.inj (sourceP523L73S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0000.rowP523L73S0O0 p w inside
  · subst k
    have same : P523L73S1O0.box = b := Option.some.inj (sourceP523L73S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0000.rowP523L73S1O0 p w inside
  · subst k
    have same : P523L73S2O0.box = b := Option.some.inj (sourceP523L73S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0000.rowP523L73S2O0 p w inside
  · subst k
    have same : P523L73S3O0.box = b := Option.some.inj (sourceP523L73S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0000.rowP523L73S3O0 p w inside
  · subst k
    have same : P523L73S4O0.box = b := Option.some.inj (sourceP523L73S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0000.rowP523L73S4O0 p w inside
  · subst k
    have same : P523L73S5O0.box = b := Option.some.inj (sourceP523L73S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0000.rowP523L73S5O0 p w inside
  · subst k
    have same : P523L289S2O0.box = b := Option.some.inj (sourceP523L289S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0000.rowP523L289S2O0 p w inside
  · subst k
    have same : P523L289S3O0.box = b := Option.some.inj (sourceP523L289S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0000.rowP523L289S3O0 p w inside
  · subst k
    have same : P523L289S4O0.box = b := Option.some.inj (sourceP523L289S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0000.rowP523L289S4O0 p w inside
  · subst k
    have same : P523L289S5O0.box = b := Option.some.inj (sourceP523L289S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0000.rowP523L289S5O0 p w inside
  · subst k
    have same : P523L289S6O0.box = b := Option.some.inj (sourceP523L289S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0000.rowP523L289S6O0 p w inside
  · subst k
    have same : P523L308S0O0.box = b := Option.some.inj (sourceP523L308S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0000.rowP523L308S0O0 p w inside
  · subst k
    have same : P523L312S2O0.box = b := Option.some.inj (sourceP523L312S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0000.rowP523L312S2O0 p w inside
  · subst k
    have same : P523L312S3O0.box = b := Option.some.inj (sourceP523L312S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0000.rowP523L312S3O0 p w inside
  · subst k
    have same : P523L312S4O0.box = b := Option.some.inj (sourceP523L312S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0000.rowP523L312S4O0 p w inside
  · subst k
    have same : P523L312S5O0.box = b := Option.some.inj (sourceP523L312S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0523Block0000.rowP523L312S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0523Block0000
