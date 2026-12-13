import Cloud.Route.Crop.AppliedLinksPart0848Block0012
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((848,3850,2,0),P848L3850S2O0.box),((848,3863,2,0),P848L3863S2O0.box),((848,3864,1,0),P848L3864S1O0.box),((848,3866,5,0),P848L3866S5O0.box),((848,3876,0,0),P848L3876S0O0.box),((848,3876,1,0),P848L3876S1O0.box),((848,3876,2,0),P848L3876S2O0.box),((848,3876,3,0),P848L3876S3O0.box),((848,3876,4,0),P848L3876S4O0.box),((848,3876,5,0),P848L3876S5O0.box),((848,3876,6,0),P848L3876S6O0.box),((848,3884,4,0),P848L3884S4O0.box),((848,3884,5,0),P848L3884S5O0.box),((848,3892,5,0),P848L3892S5O0.box),((848,3896,1,0),P848L3896S1O0.box),((848,3896,6,0),P848L3896S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP848L3850S2O0 : source (848,3850,2,0) = some P848L3850S2O0.box := rfl
theorem sourceP848L3863S2O0 : source (848,3863,2,0) = some P848L3863S2O0.box := rfl
theorem sourceP848L3864S1O0 : source (848,3864,1,0) = some P848L3864S1O0.box := rfl
theorem sourceP848L3866S5O0 : source (848,3866,5,0) = some P848L3866S5O0.box := rfl
theorem sourceP848L3876S0O0 : source (848,3876,0,0) = some P848L3876S0O0.box := rfl
theorem sourceP848L3876S1O0 : source (848,3876,1,0) = some P848L3876S1O0.box := rfl
theorem sourceP848L3876S2O0 : source (848,3876,2,0) = some P848L3876S2O0.box := rfl
theorem sourceP848L3876S3O0 : source (848,3876,3,0) = some P848L3876S3O0.box := rfl
theorem sourceP848L3876S4O0 : source (848,3876,4,0) = some P848L3876S4O0.box := rfl
theorem sourceP848L3876S5O0 : source (848,3876,5,0) = some P848L3876S5O0.box := rfl
theorem sourceP848L3876S6O0 : source (848,3876,6,0) = some P848L3876S6O0.box := rfl
theorem sourceP848L3884S4O0 : source (848,3884,4,0) = some P848L3884S4O0.box := rfl
theorem sourceP848L3884S5O0 : source (848,3884,5,0) = some P848L3884S5O0.box := rfl
theorem sourceP848L3892S5O0 : source (848,3892,5,0) = some P848L3892S5O0.box := rfl
theorem sourceP848L3896S1O0 : source (848,3896,1,0) = some P848L3896S1O0.box := rfl
theorem sourceP848L3896S6O0 : source (848,3896,6,0) = some P848L3896S6O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (848,3850,2,0) ∨ k = (848,3863,2,0) ∨ k = (848,3864,1,0) ∨ k = (848,3866,5,0) ∨ k = (848,3876,0,0) ∨ k = (848,3876,1,0) ∨ k = (848,3876,2,0) ∨ k = (848,3876,3,0) ∨ k = (848,3876,4,0) ∨ k = (848,3876,5,0) ∨ k = (848,3876,6,0) ∨ k = (848,3884,4,0) ∨ k = (848,3884,5,0) ∨ k = (848,3892,5,0) ∨ k = (848,3896,1,0) ∨ k = (848,3896,6,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0848.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P848L3850S2O0.box = b := Option.some.inj (sourceP848L3850S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0012.rowP848L3850S2O0 p w inside
  · subst k
    have same : P848L3863S2O0.box = b := Option.some.inj (sourceP848L3863S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0012.rowP848L3863S2O0 p w inside
  · subst k
    have same : P848L3864S1O0.box = b := Option.some.inj (sourceP848L3864S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0012.rowP848L3864S1O0 p w inside
  · subst k
    have same : P848L3866S5O0.box = b := Option.some.inj (sourceP848L3866S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0012.rowP848L3866S5O0 p w inside
  · subst k
    have same : P848L3876S0O0.box = b := Option.some.inj (sourceP848L3876S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0012.rowP848L3876S0O0 p w inside
  · subst k
    have same : P848L3876S1O0.box = b := Option.some.inj (sourceP848L3876S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0012.rowP848L3876S1O0 p w inside
  · subst k
    have same : P848L3876S2O0.box = b := Option.some.inj (sourceP848L3876S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0012.rowP848L3876S2O0 p w inside
  · subst k
    have same : P848L3876S3O0.box = b := Option.some.inj (sourceP848L3876S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0012.rowP848L3876S3O0 p w inside
  · subst k
    have same : P848L3876S4O0.box = b := Option.some.inj (sourceP848L3876S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0012.rowP848L3876S4O0 p w inside
  · subst k
    have same : P848L3876S5O0.box = b := Option.some.inj (sourceP848L3876S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0012.rowP848L3876S5O0 p w inside
  · subst k
    have same : P848L3876S6O0.box = b := Option.some.inj (sourceP848L3876S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0012.rowP848L3876S6O0 p w inside
  · subst k
    have same : P848L3884S4O0.box = b := Option.some.inj (sourceP848L3884S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0012.rowP848L3884S4O0 p w inside
  · subst k
    have same : P848L3884S5O0.box = b := Option.some.inj (sourceP848L3884S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0012.rowP848L3884S5O0 p w inside
  · subst k
    have same : P848L3892S5O0.box = b := Option.some.inj (sourceP848L3892S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0012.rowP848L3892S5O0 p w inside
  · subst k
    have same : P848L3896S1O0.box = b := Option.some.inj (sourceP848L3896S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0012.rowP848L3896S1O0 p w inside
  · subst k
    have same : P848L3896S6O0.box = b := Option.some.inj (sourceP848L3896S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0012.rowP848L3896S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0012
