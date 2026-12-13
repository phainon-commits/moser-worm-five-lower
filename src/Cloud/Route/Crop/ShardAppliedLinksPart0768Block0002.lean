import Cloud.Route.Crop.AppliedLinksPart0768Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,1527,0,0),P768L1527S0O0.box),((768,1527,2,0),P768L1527S2O0.box),((768,1729,0,0),P768L1729S0O0.box),((768,1729,1,0),P768L1729S1O0.box),((768,1729,2,0),P768L1729S2O0.box),((768,1729,3,0),P768L1729S3O0.box),((768,1729,4,0),P768L1729S4O0.box),((768,1916,0,0),P768L1916S0O0.box),((768,1916,1,0),P768L1916S1O0.box),((768,1933,0,0),P768L1933S0O0.box),((768,1937,0,0),P768L1937S0O0.box),((768,1969,3,0),P768L1969S3O0.box),((768,1969,4,0),P768L1969S4O0.box),((768,1969,5,0),P768L1969S5O0.box),((768,1985,0,0),P768L1985S0O0.box),((768,1985,2,0),P768L1985S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L1527S0O0 : source (768,1527,0,0) = some P768L1527S0O0.box := rfl
theorem sourceP768L1527S2O0 : source (768,1527,2,0) = some P768L1527S2O0.box := rfl
theorem sourceP768L1729S0O0 : source (768,1729,0,0) = some P768L1729S0O0.box := rfl
theorem sourceP768L1729S1O0 : source (768,1729,1,0) = some P768L1729S1O0.box := rfl
theorem sourceP768L1729S2O0 : source (768,1729,2,0) = some P768L1729S2O0.box := rfl
theorem sourceP768L1729S3O0 : source (768,1729,3,0) = some P768L1729S3O0.box := rfl
theorem sourceP768L1729S4O0 : source (768,1729,4,0) = some P768L1729S4O0.box := rfl
theorem sourceP768L1916S0O0 : source (768,1916,0,0) = some P768L1916S0O0.box := rfl
theorem sourceP768L1916S1O0 : source (768,1916,1,0) = some P768L1916S1O0.box := rfl
theorem sourceP768L1933S0O0 : source (768,1933,0,0) = some P768L1933S0O0.box := rfl
theorem sourceP768L1937S0O0 : source (768,1937,0,0) = some P768L1937S0O0.box := rfl
theorem sourceP768L1969S3O0 : source (768,1969,3,0) = some P768L1969S3O0.box := rfl
theorem sourceP768L1969S4O0 : source (768,1969,4,0) = some P768L1969S4O0.box := rfl
theorem sourceP768L1969S5O0 : source (768,1969,5,0) = some P768L1969S5O0.box := rfl
theorem sourceP768L1985S0O0 : source (768,1985,0,0) = some P768L1985S0O0.box := rfl
theorem sourceP768L1985S2O0 : source (768,1985,2,0) = some P768L1985S2O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,1527,0,0) ∨ k = (768,1527,2,0) ∨ k = (768,1729,0,0) ∨ k = (768,1729,1,0) ∨ k = (768,1729,2,0) ∨ k = (768,1729,3,0) ∨ k = (768,1729,4,0) ∨ k = (768,1916,0,0) ∨ k = (768,1916,1,0) ∨ k = (768,1933,0,0) ∨ k = (768,1937,0,0) ∨ k = (768,1969,3,0) ∨ k = (768,1969,4,0) ∨ k = (768,1969,5,0) ∨ k = (768,1985,0,0) ∨ k = (768,1985,2,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L1527S0O0.box = b := Option.some.inj (sourceP768L1527S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0002.rowP768L1527S0O0 p w inside
  · subst k
    have same : P768L1527S2O0.box = b := Option.some.inj (sourceP768L1527S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0002.rowP768L1527S2O0 p w inside
  · subst k
    have same : P768L1729S0O0.box = b := Option.some.inj (sourceP768L1729S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0002.rowP768L1729S0O0 p w inside
  · subst k
    have same : P768L1729S1O0.box = b := Option.some.inj (sourceP768L1729S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0002.rowP768L1729S1O0 p w inside
  · subst k
    have same : P768L1729S2O0.box = b := Option.some.inj (sourceP768L1729S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0002.rowP768L1729S2O0 p w inside
  · subst k
    have same : P768L1729S3O0.box = b := Option.some.inj (sourceP768L1729S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0002.rowP768L1729S3O0 p w inside
  · subst k
    have same : P768L1729S4O0.box = b := Option.some.inj (sourceP768L1729S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0002.rowP768L1729S4O0 p w inside
  · subst k
    have same : P768L1916S0O0.box = b := Option.some.inj (sourceP768L1916S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0002.rowP768L1916S0O0 p w inside
  · subst k
    have same : P768L1916S1O0.box = b := Option.some.inj (sourceP768L1916S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0002.rowP768L1916S1O0 p w inside
  · subst k
    have same : P768L1933S0O0.box = b := Option.some.inj (sourceP768L1933S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0002.rowP768L1933S0O0 p w inside
  · subst k
    have same : P768L1937S0O0.box = b := Option.some.inj (sourceP768L1937S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0002.rowP768L1937S0O0 p w inside
  · subst k
    have same : P768L1969S3O0.box = b := Option.some.inj (sourceP768L1969S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0002.rowP768L1969S3O0 p w inside
  · subst k
    have same : P768L1969S4O0.box = b := Option.some.inj (sourceP768L1969S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0002.rowP768L1969S4O0 p w inside
  · subst k
    have same : P768L1969S5O0.box = b := Option.some.inj (sourceP768L1969S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0002.rowP768L1969S5O0 p w inside
  · subst k
    have same : P768L1985S0O0.box = b := Option.some.inj (sourceP768L1985S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0002.rowP768L1985S0O0 p w inside
  · subst k
    have same : P768L1985S2O0.box = b := Option.some.inj (sourceP768L1985S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0002.rowP768L1985S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0002
