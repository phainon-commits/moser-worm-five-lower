import Cloud.Route.Crop.AppliedLinksPart0113Block0046
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0046
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,6187,3,0),P113L6187S3O0.box),((113,6626,1,0),P113L6626S1O0.box),((113,6626,2,0),P113L6626S2O0.box),((113,6652,3,0),P113L6652S3O0.box),((113,6652,4,0),P113L6652S4O0.box),((113,6655,0,0),P113L6655S0O0.box),((113,6655,2,0),P113L6655S2O0.box),((113,6683,4,0),P113L6683S4O0.box),((113,6683,5,0),P113L6683S5O0.box),((113,6700,0,0),P113L6700S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L6187S3O0 : source (113,6187,3,0) = some P113L6187S3O0.box := rfl
theorem sourceP113L6626S1O0 : source (113,6626,1,0) = some P113L6626S1O0.box := rfl
theorem sourceP113L6626S2O0 : source (113,6626,2,0) = some P113L6626S2O0.box := rfl
theorem sourceP113L6652S3O0 : source (113,6652,3,0) = some P113L6652S3O0.box := rfl
theorem sourceP113L6652S4O0 : source (113,6652,4,0) = some P113L6652S4O0.box := rfl
theorem sourceP113L6655S0O0 : source (113,6655,0,0) = some P113L6655S0O0.box := rfl
theorem sourceP113L6655S2O0 : source (113,6655,2,0) = some P113L6655S2O0.box := rfl
theorem sourceP113L6683S4O0 : source (113,6683,4,0) = some P113L6683S4O0.box := rfl
theorem sourceP113L6683S5O0 : source (113,6683,5,0) = some P113L6683S5O0.box := rfl
theorem sourceP113L6700S0O0 : source (113,6700,0,0) = some P113L6700S0O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,6187,3,0) ∨ k = (113,6626,1,0) ∨ k = (113,6626,2,0) ∨ k = (113,6652,3,0) ∨ k = (113,6652,4,0) ∨ k = (113,6655,0,0) ∨ k = (113,6655,2,0) ∨ k = (113,6683,4,0) ∨ k = (113,6683,5,0) ∨ k = (113,6700,0,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · subst k
    have same : P113L6187S3O0.box = b := Option.some.inj (sourceP113L6187S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0046.rowP113L6187S3O0 p w inside
  · subst k
    have same : P113L6626S1O0.box = b := Option.some.inj (sourceP113L6626S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0046.rowP113L6626S1O0 p w inside
  · subst k
    have same : P113L6626S2O0.box = b := Option.some.inj (sourceP113L6626S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0046.rowP113L6626S2O0 p w inside
  · subst k
    have same : P113L6652S3O0.box = b := Option.some.inj (sourceP113L6652S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0046.rowP113L6652S3O0 p w inside
  · subst k
    have same : P113L6652S4O0.box = b := Option.some.inj (sourceP113L6652S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0046.rowP113L6652S4O0 p w inside
  · subst k
    have same : P113L6655S0O0.box = b := Option.some.inj (sourceP113L6655S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0046.rowP113L6655S0O0 p w inside
  · subst k
    have same : P113L6655S2O0.box = b := Option.some.inj (sourceP113L6655S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0046.rowP113L6655S2O0 p w inside
  · subst k
    have same : P113L6683S4O0.box = b := Option.some.inj (sourceP113L6683S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0046.rowP113L6683S4O0 p w inside
  · subst k
    have same : P113L6683S5O0.box = b := Option.some.inj (sourceP113L6683S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0046.rowP113L6683S5O0 p w inside
  · subst k
    have same : P113L6700S0O0.box = b := Option.some.inj (sourceP113L6700S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0046.rowP113L6700S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0046
