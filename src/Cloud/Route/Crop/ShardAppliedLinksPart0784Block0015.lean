import Cloud.Route.Crop.AppliedLinksPart0784Block0015
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0015
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,10837,20,0),P784L10837S20O0.box),((784,10893,8,0),P784L10893S8O0.box),((784,10893,9,0),P784L10893S9O0.box),((784,10949,2,0),P784L10949S2O0.box),((784,10950,2,0),P784L10950S2O0.box),((784,10964,2,0),P784L10964S2O0.box),((784,10975,2,0),P784L10975S2O0.box),((784,10975,5,0),P784L10975S5O0.box),((784,11001,0,0),P784L11001S0O0.box),((784,11002,0,0),P784L11002S0O0.box),((784,11002,6,0),P784L11002S6O0.box),((784,11065,4,0),P784L11065S4O0.box),((784,11083,0,0),P784L11083S0O0.box),((784,11345,0,0),P784L11345S0O0.box),((784,11345,1,0),P784L11345S1O0.box),((784,11380,0,0),P784L11380S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L10837S20O0 : source (784,10837,20,0) = some P784L10837S20O0.box := rfl
theorem sourceP784L10893S8O0 : source (784,10893,8,0) = some P784L10893S8O0.box := rfl
theorem sourceP784L10893S9O0 : source (784,10893,9,0) = some P784L10893S9O0.box := rfl
theorem sourceP784L10949S2O0 : source (784,10949,2,0) = some P784L10949S2O0.box := rfl
theorem sourceP784L10950S2O0 : source (784,10950,2,0) = some P784L10950S2O0.box := rfl
theorem sourceP784L10964S2O0 : source (784,10964,2,0) = some P784L10964S2O0.box := rfl
theorem sourceP784L10975S2O0 : source (784,10975,2,0) = some P784L10975S2O0.box := rfl
theorem sourceP784L10975S5O0 : source (784,10975,5,0) = some P784L10975S5O0.box := rfl
theorem sourceP784L11001S0O0 : source (784,11001,0,0) = some P784L11001S0O0.box := rfl
theorem sourceP784L11002S0O0 : source (784,11002,0,0) = some P784L11002S0O0.box := rfl
theorem sourceP784L11002S6O0 : source (784,11002,6,0) = some P784L11002S6O0.box := rfl
theorem sourceP784L11065S4O0 : source (784,11065,4,0) = some P784L11065S4O0.box := rfl
theorem sourceP784L11083S0O0 : source (784,11083,0,0) = some P784L11083S0O0.box := rfl
theorem sourceP784L11345S0O0 : source (784,11345,0,0) = some P784L11345S0O0.box := rfl
theorem sourceP784L11345S1O0 : source (784,11345,1,0) = some P784L11345S1O0.box := rfl
theorem sourceP784L11380S0O0 : source (784,11380,0,0) = some P784L11380S0O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,10837,20,0) ∨ k = (784,10893,8,0) ∨ k = (784,10893,9,0) ∨ k = (784,10949,2,0) ∨ k = (784,10950,2,0) ∨ k = (784,10964,2,0) ∨ k = (784,10975,2,0) ∨ k = (784,10975,5,0) ∨ k = (784,11001,0,0) ∨ k = (784,11002,0,0) ∨ k = (784,11002,6,0) ∨ k = (784,11065,4,0) ∨ k = (784,11083,0,0) ∨ k = (784,11345,0,0) ∨ k = (784,11345,1,0) ∨ k = (784,11380,0,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P784L10837S20O0.box = b := Option.some.inj (sourceP784L10837S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0015.rowP784L10837S20O0 p w inside
  · subst k
    have same : P784L10893S8O0.box = b := Option.some.inj (sourceP784L10893S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0015.rowP784L10893S8O0 p w inside
  · subst k
    have same : P784L10893S9O0.box = b := Option.some.inj (sourceP784L10893S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0015.rowP784L10893S9O0 p w inside
  · subst k
    have same : P784L10949S2O0.box = b := Option.some.inj (sourceP784L10949S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0015.rowP784L10949S2O0 p w inside
  · subst k
    have same : P784L10950S2O0.box = b := Option.some.inj (sourceP784L10950S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0015.rowP784L10950S2O0 p w inside
  · subst k
    have same : P784L10964S2O0.box = b := Option.some.inj (sourceP784L10964S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0015.rowP784L10964S2O0 p w inside
  · subst k
    have same : P784L10975S2O0.box = b := Option.some.inj (sourceP784L10975S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0015.rowP784L10975S2O0 p w inside
  · subst k
    have same : P784L10975S5O0.box = b := Option.some.inj (sourceP784L10975S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0015.rowP784L10975S5O0 p w inside
  · subst k
    have same : P784L11001S0O0.box = b := Option.some.inj (sourceP784L11001S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0015.rowP784L11001S0O0 p w inside
  · subst k
    have same : P784L11002S0O0.box = b := Option.some.inj (sourceP784L11002S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0015.rowP784L11002S0O0 p w inside
  · subst k
    have same : P784L11002S6O0.box = b := Option.some.inj (sourceP784L11002S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0015.rowP784L11002S6O0 p w inside
  · subst k
    have same : P784L11065S4O0.box = b := Option.some.inj (sourceP784L11065S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0015.rowP784L11065S4O0 p w inside
  · subst k
    have same : P784L11083S0O0.box = b := Option.some.inj (sourceP784L11083S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0015.rowP784L11083S0O0 p w inside
  · subst k
    have same : P784L11345S0O0.box = b := Option.some.inj (sourceP784L11345S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0015.rowP784L11345S0O0 p w inside
  · subst k
    have same : P784L11345S1O0.box = b := Option.some.inj (sourceP784L11345S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0015.rowP784L11345S1O0 p w inside
  · subst k
    have same : P784L11380S0O0.box = b := Option.some.inj (sourceP784L11380S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0015.rowP784L11380S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0015
