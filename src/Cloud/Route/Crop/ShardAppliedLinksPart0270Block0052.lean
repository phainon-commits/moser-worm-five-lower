import Cloud.Route.Crop.AppliedLinksPart0270Block0052
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0052
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,13590,0,0),P270L13590S0O0.box),((270,13591,1,0),P270L13591S1O0.box),((270,13591,2,0),P270L13591S2O0.box),((270,13591,3,0),P270L13591S3O0.box),((270,13598,19,0),P270L13598S19O0.box),((270,13630,0,0),P270L13630S0O0.box),((270,13640,0,0),P270L13640S0O0.box),((270,13640,1,0),P270L13640S1O0.box),((270,13640,2,0),P270L13640S2O0.box),((270,13640,3,0),P270L13640S3O0.box),((270,13843,2,0),P270L13843S2O0.box),((270,13843,5,0),P270L13843S5O0.box),((270,13843,7,0),P270L13843S7O0.box),((270,13843,9,0),P270L13843S9O0.box),((270,13844,1,0),P270L13844S1O0.box),((270,13847,4,0),P270L13847S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L13590S0O0 : source (270,13590,0,0) = some P270L13590S0O0.box := rfl
theorem sourceP270L13591S1O0 : source (270,13591,1,0) = some P270L13591S1O0.box := rfl
theorem sourceP270L13591S2O0 : source (270,13591,2,0) = some P270L13591S2O0.box := rfl
theorem sourceP270L13591S3O0 : source (270,13591,3,0) = some P270L13591S3O0.box := rfl
theorem sourceP270L13598S19O0 : source (270,13598,19,0) = some P270L13598S19O0.box := rfl
theorem sourceP270L13630S0O0 : source (270,13630,0,0) = some P270L13630S0O0.box := rfl
theorem sourceP270L13640S0O0 : source (270,13640,0,0) = some P270L13640S0O0.box := rfl
theorem sourceP270L13640S1O0 : source (270,13640,1,0) = some P270L13640S1O0.box := rfl
theorem sourceP270L13640S2O0 : source (270,13640,2,0) = some P270L13640S2O0.box := rfl
theorem sourceP270L13640S3O0 : source (270,13640,3,0) = some P270L13640S3O0.box := rfl
theorem sourceP270L13843S2O0 : source (270,13843,2,0) = some P270L13843S2O0.box := rfl
theorem sourceP270L13843S5O0 : source (270,13843,5,0) = some P270L13843S5O0.box := rfl
theorem sourceP270L13843S7O0 : source (270,13843,7,0) = some P270L13843S7O0.box := rfl
theorem sourceP270L13843S9O0 : source (270,13843,9,0) = some P270L13843S9O0.box := rfl
theorem sourceP270L13844S1O0 : source (270,13844,1,0) = some P270L13844S1O0.box := rfl
theorem sourceP270L13847S4O0 : source (270,13847,4,0) = some P270L13847S4O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,13590,0,0) ∨ k = (270,13591,1,0) ∨ k = (270,13591,2,0) ∨ k = (270,13591,3,0) ∨ k = (270,13598,19,0) ∨ k = (270,13630,0,0) ∨ k = (270,13640,0,0) ∨ k = (270,13640,1,0) ∨ k = (270,13640,2,0) ∨ k = (270,13640,3,0) ∨ k = (270,13843,2,0) ∨ k = (270,13843,5,0) ∨ k = (270,13843,7,0) ∨ k = (270,13843,9,0) ∨ k = (270,13844,1,0) ∨ k = (270,13847,4,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L13590S0O0.box = b := Option.some.inj (sourceP270L13590S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0052.rowP270L13590S0O0 p w inside
  · subst k
    have same : P270L13591S1O0.box = b := Option.some.inj (sourceP270L13591S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0052.rowP270L13591S1O0 p w inside
  · subst k
    have same : P270L13591S2O0.box = b := Option.some.inj (sourceP270L13591S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0052.rowP270L13591S2O0 p w inside
  · subst k
    have same : P270L13591S3O0.box = b := Option.some.inj (sourceP270L13591S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0052.rowP270L13591S3O0 p w inside
  · subst k
    have same : P270L13598S19O0.box = b := Option.some.inj (sourceP270L13598S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0052.rowP270L13598S19O0 p w inside
  · subst k
    have same : P270L13630S0O0.box = b := Option.some.inj (sourceP270L13630S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0052.rowP270L13630S0O0 p w inside
  · subst k
    have same : P270L13640S0O0.box = b := Option.some.inj (sourceP270L13640S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0052.rowP270L13640S0O0 p w inside
  · subst k
    have same : P270L13640S1O0.box = b := Option.some.inj (sourceP270L13640S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0052.rowP270L13640S1O0 p w inside
  · subst k
    have same : P270L13640S2O0.box = b := Option.some.inj (sourceP270L13640S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0052.rowP270L13640S2O0 p w inside
  · subst k
    have same : P270L13640S3O0.box = b := Option.some.inj (sourceP270L13640S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0052.rowP270L13640S3O0 p w inside
  · subst k
    have same : P270L13843S2O0.box = b := Option.some.inj (sourceP270L13843S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0052.rowP270L13843S2O0 p w inside
  · subst k
    have same : P270L13843S5O0.box = b := Option.some.inj (sourceP270L13843S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0052.rowP270L13843S5O0 p w inside
  · subst k
    have same : P270L13843S7O0.box = b := Option.some.inj (sourceP270L13843S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0052.rowP270L13843S7O0 p w inside
  · subst k
    have same : P270L13843S9O0.box = b := Option.some.inj (sourceP270L13843S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0052.rowP270L13843S9O0 p w inside
  · subst k
    have same : P270L13844S1O0.box = b := Option.some.inj (sourceP270L13844S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0052.rowP270L13844S1O0 p w inside
  · subst k
    have same : P270L13847S4O0.box = b := Option.some.inj (sourceP270L13847S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0052.rowP270L13847S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0052
