import Cloud.Route.Crop.AppliedLinksPart0380Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0380Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((380,2096,3,0),P380L2096S3O0.box),((380,2096,4,0),P380L2096S4O0.box),((380,2113,0,0),P380L2113S0O0.box),((380,2113,1,0),P380L2113S1O0.box),((380,2113,2,0),P380L2113S2O0.box),((380,2113,3,0),P380L2113S3O0.box),((380,2113,4,0),P380L2113S4O0.box),((380,2113,5,0),P380L2113S5O0.box),((380,2304,1,0),P380L2304S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP380L2096S3O0 : source (380,2096,3,0) = some P380L2096S3O0.box := rfl
theorem sourceP380L2096S4O0 : source (380,2096,4,0) = some P380L2096S4O0.box := rfl
theorem sourceP380L2113S0O0 : source (380,2113,0,0) = some P380L2113S0O0.box := rfl
theorem sourceP380L2113S1O0 : source (380,2113,1,0) = some P380L2113S1O0.box := rfl
theorem sourceP380L2113S2O0 : source (380,2113,2,0) = some P380L2113S2O0.box := rfl
theorem sourceP380L2113S3O0 : source (380,2113,3,0) = some P380L2113S3O0.box := rfl
theorem sourceP380L2113S4O0 : source (380,2113,4,0) = some P380L2113S4O0.box := rfl
theorem sourceP380L2113S5O0 : source (380,2113,5,0) = some P380L2113S5O0.box := rfl
theorem sourceP380L2304S1O0 : source (380,2304,1,0) = some P380L2304S1O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (380,2096,3,0) ∨ k = (380,2096,4,0) ∨ k = (380,2113,0,0) ∨ k = (380,2113,1,0) ∨ k = (380,2113,2,0) ∨ k = (380,2113,3,0) ∨ k = (380,2113,4,0) ∨ k = (380,2113,5,0) ∨ k = (380,2304,1,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0380.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · subst k
    have same : P380L2096S3O0.box = b := Option.some.inj (sourceP380L2096S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0006.rowP380L2096S3O0 p w inside
  · subst k
    have same : P380L2096S4O0.box = b := Option.some.inj (sourceP380L2096S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0006.rowP380L2096S4O0 p w inside
  · subst k
    have same : P380L2113S0O0.box = b := Option.some.inj (sourceP380L2113S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0006.rowP380L2113S0O0 p w inside
  · subst k
    have same : P380L2113S1O0.box = b := Option.some.inj (sourceP380L2113S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0006.rowP380L2113S1O0 p w inside
  · subst k
    have same : P380L2113S2O0.box = b := Option.some.inj (sourceP380L2113S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0006.rowP380L2113S2O0 p w inside
  · subst k
    have same : P380L2113S3O0.box = b := Option.some.inj (sourceP380L2113S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0006.rowP380L2113S3O0 p w inside
  · subst k
    have same : P380L2113S4O0.box = b := Option.some.inj (sourceP380L2113S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0006.rowP380L2113S4O0 p w inside
  · subst k
    have same : P380L2113S5O0.box = b := Option.some.inj (sourceP380L2113S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0006.rowP380L2113S5O0 p w inside
  · subst k
    have same : P380L2304S1O0.box = b := Option.some.inj (sourceP380L2304S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0006.rowP380L2304S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0380Block0006
