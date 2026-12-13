import Cloud.Route.Crop.AppliedLinksPart0894Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0894Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((894,2584,0,0),P894L2584S0O0.box),((894,2584,1,0),P894L2584S1O0.box),((894,2584,2,0),P894L2584S2O0.box),((894,2596,0,0),P894L2596S0O0.box),((894,2596,1,0),P894L2596S1O0.box),((894,2596,2,0),P894L2596S2O0.box),((894,2596,3,0),P894L2596S3O0.box),((894,2596,4,0),P894L2596S4O0.box),((894,2596,5,0),P894L2596S5O0.box),((894,2625,0,0),P894L2625S0O0.box),((894,2625,1,0),P894L2625S1O0.box),((894,2625,2,0),P894L2625S2O0.box),((894,2625,3,0),P894L2625S3O0.box),((894,2625,4,0),P894L2625S4O0.box),((894,2625,5,0),P894L2625S5O0.box),((894,3196,0,0),P894L3196S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP894L2584S0O0 : source (894,2584,0,0) = some P894L2584S0O0.box := rfl
theorem sourceP894L2584S1O0 : source (894,2584,1,0) = some P894L2584S1O0.box := rfl
theorem sourceP894L2584S2O0 : source (894,2584,2,0) = some P894L2584S2O0.box := rfl
theorem sourceP894L2596S0O0 : source (894,2596,0,0) = some P894L2596S0O0.box := rfl
theorem sourceP894L2596S1O0 : source (894,2596,1,0) = some P894L2596S1O0.box := rfl
theorem sourceP894L2596S2O0 : source (894,2596,2,0) = some P894L2596S2O0.box := rfl
theorem sourceP894L2596S3O0 : source (894,2596,3,0) = some P894L2596S3O0.box := rfl
theorem sourceP894L2596S4O0 : source (894,2596,4,0) = some P894L2596S4O0.box := rfl
theorem sourceP894L2596S5O0 : source (894,2596,5,0) = some P894L2596S5O0.box := rfl
theorem sourceP894L2625S0O0 : source (894,2625,0,0) = some P894L2625S0O0.box := rfl
theorem sourceP894L2625S1O0 : source (894,2625,1,0) = some P894L2625S1O0.box := rfl
theorem sourceP894L2625S2O0 : source (894,2625,2,0) = some P894L2625S2O0.box := rfl
theorem sourceP894L2625S3O0 : source (894,2625,3,0) = some P894L2625S3O0.box := rfl
theorem sourceP894L2625S4O0 : source (894,2625,4,0) = some P894L2625S4O0.box := rfl
theorem sourceP894L2625S5O0 : source (894,2625,5,0) = some P894L2625S5O0.box := rfl
theorem sourceP894L3196S0O0 : source (894,3196,0,0) = some P894L3196S0O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (894,2584,0,0) ∨ k = (894,2584,1,0) ∨ k = (894,2584,2,0) ∨ k = (894,2596,0,0) ∨ k = (894,2596,1,0) ∨ k = (894,2596,2,0) ∨ k = (894,2596,3,0) ∨ k = (894,2596,4,0) ∨ k = (894,2596,5,0) ∨ k = (894,2625,0,0) ∨ k = (894,2625,1,0) ∨ k = (894,2625,2,0) ∨ k = (894,2625,3,0) ∨ k = (894,2625,4,0) ∨ k = (894,2625,5,0) ∨ k = (894,3196,0,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0894.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P894L2584S0O0.box = b := Option.some.inj (sourceP894L2584S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0002.rowP894L2584S0O0 p w inside
  · subst k
    have same : P894L2584S1O0.box = b := Option.some.inj (sourceP894L2584S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0002.rowP894L2584S1O0 p w inside
  · subst k
    have same : P894L2584S2O0.box = b := Option.some.inj (sourceP894L2584S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0002.rowP894L2584S2O0 p w inside
  · subst k
    have same : P894L2596S0O0.box = b := Option.some.inj (sourceP894L2596S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0002.rowP894L2596S0O0 p w inside
  · subst k
    have same : P894L2596S1O0.box = b := Option.some.inj (sourceP894L2596S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0002.rowP894L2596S1O0 p w inside
  · subst k
    have same : P894L2596S2O0.box = b := Option.some.inj (sourceP894L2596S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0002.rowP894L2596S2O0 p w inside
  · subst k
    have same : P894L2596S3O0.box = b := Option.some.inj (sourceP894L2596S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0002.rowP894L2596S3O0 p w inside
  · subst k
    have same : P894L2596S4O0.box = b := Option.some.inj (sourceP894L2596S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0002.rowP894L2596S4O0 p w inside
  · subst k
    have same : P894L2596S5O0.box = b := Option.some.inj (sourceP894L2596S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0002.rowP894L2596S5O0 p w inside
  · subst k
    have same : P894L2625S0O0.box = b := Option.some.inj (sourceP894L2625S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0002.rowP894L2625S0O0 p w inside
  · subst k
    have same : P894L2625S1O0.box = b := Option.some.inj (sourceP894L2625S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0002.rowP894L2625S1O0 p w inside
  · subst k
    have same : P894L2625S2O0.box = b := Option.some.inj (sourceP894L2625S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0002.rowP894L2625S2O0 p w inside
  · subst k
    have same : P894L2625S3O0.box = b := Option.some.inj (sourceP894L2625S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0002.rowP894L2625S3O0 p w inside
  · subst k
    have same : P894L2625S4O0.box = b := Option.some.inj (sourceP894L2625S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0002.rowP894L2625S4O0 p w inside
  · subst k
    have same : P894L2625S5O0.box = b := Option.some.inj (sourceP894L2625S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0002.rowP894L2625S5O0 p w inside
  · subst k
    have same : P894L3196S0O0.box = b := Option.some.inj (sourceP894L3196S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0002.rowP894L3196S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0894Block0002
