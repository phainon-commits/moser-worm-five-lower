import Cloud.Route.Crop.AppliedLinksPart0012Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0012Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((12,334,0,0),P12L334S0O0.box),((12,334,1,0),P12L334S1O0.box),((12,367,0,0),P12L367S0O0.box),((12,367,1,0),P12L367S1O0.box),((12,367,2,0),P12L367S2O0.box),((12,367,3,0),P12L367S3O0.box),((12,367,4,0),P12L367S4O0.box),((12,380,0,0),P12L380S0O0.box),((12,380,1,0),P12L380S1O0.box),((12,535,1,0),P12L535S1O0.box),((12,535,2,0),P12L535S2O0.box),((12,535,4,0),P12L535S4O0.box),((12,535,5,0),P12L535S5O0.box),((12,535,11,0),P12L535S11O0.box),((12,633,0,0),P12L633S0O0.box),((12,633,1,0),P12L633S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP12L334S0O0 : source (12,334,0,0) = some P12L334S0O0.box := rfl
theorem sourceP12L334S1O0 : source (12,334,1,0) = some P12L334S1O0.box := rfl
theorem sourceP12L367S0O0 : source (12,367,0,0) = some P12L367S0O0.box := rfl
theorem sourceP12L367S1O0 : source (12,367,1,0) = some P12L367S1O0.box := rfl
theorem sourceP12L367S2O0 : source (12,367,2,0) = some P12L367S2O0.box := rfl
theorem sourceP12L367S3O0 : source (12,367,3,0) = some P12L367S3O0.box := rfl
theorem sourceP12L367S4O0 : source (12,367,4,0) = some P12L367S4O0.box := rfl
theorem sourceP12L380S0O0 : source (12,380,0,0) = some P12L380S0O0.box := rfl
theorem sourceP12L380S1O0 : source (12,380,1,0) = some P12L380S1O0.box := rfl
theorem sourceP12L535S1O0 : source (12,535,1,0) = some P12L535S1O0.box := rfl
theorem sourceP12L535S2O0 : source (12,535,2,0) = some P12L535S2O0.box := rfl
theorem sourceP12L535S4O0 : source (12,535,4,0) = some P12L535S4O0.box := rfl
theorem sourceP12L535S5O0 : source (12,535,5,0) = some P12L535S5O0.box := rfl
theorem sourceP12L535S11O0 : source (12,535,11,0) = some P12L535S11O0.box := rfl
theorem sourceP12L633S0O0 : source (12,633,0,0) = some P12L633S0O0.box := rfl
theorem sourceP12L633S1O0 : source (12,633,1,0) = some P12L633S1O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (12,334,0,0) ∨ k = (12,334,1,0) ∨ k = (12,367,0,0) ∨ k = (12,367,1,0) ∨ k = (12,367,2,0) ∨ k = (12,367,3,0) ∨ k = (12,367,4,0) ∨ k = (12,380,0,0) ∨ k = (12,380,1,0) ∨ k = (12,535,1,0) ∨ k = (12,535,2,0) ∨ k = (12,535,4,0) ∨ k = (12,535,5,0) ∨ k = (12,535,11,0) ∨ k = (12,633,0,0) ∨ k = (12,633,1,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0012.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P12L334S0O0.box = b := Option.some.inj (sourceP12L334S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0000.rowP12L334S0O0 p w inside
  · subst k
    have same : P12L334S1O0.box = b := Option.some.inj (sourceP12L334S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0000.rowP12L334S1O0 p w inside
  · subst k
    have same : P12L367S0O0.box = b := Option.some.inj (sourceP12L367S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0000.rowP12L367S0O0 p w inside
  · subst k
    have same : P12L367S1O0.box = b := Option.some.inj (sourceP12L367S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0000.rowP12L367S1O0 p w inside
  · subst k
    have same : P12L367S2O0.box = b := Option.some.inj (sourceP12L367S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0000.rowP12L367S2O0 p w inside
  · subst k
    have same : P12L367S3O0.box = b := Option.some.inj (sourceP12L367S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0000.rowP12L367S3O0 p w inside
  · subst k
    have same : P12L367S4O0.box = b := Option.some.inj (sourceP12L367S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0000.rowP12L367S4O0 p w inside
  · subst k
    have same : P12L380S0O0.box = b := Option.some.inj (sourceP12L380S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0000.rowP12L380S0O0 p w inside
  · subst k
    have same : P12L380S1O0.box = b := Option.some.inj (sourceP12L380S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0000.rowP12L380S1O0 p w inside
  · subst k
    have same : P12L535S1O0.box = b := Option.some.inj (sourceP12L535S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0000.rowP12L535S1O0 p w inside
  · subst k
    have same : P12L535S2O0.box = b := Option.some.inj (sourceP12L535S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0000.rowP12L535S2O0 p w inside
  · subst k
    have same : P12L535S4O0.box = b := Option.some.inj (sourceP12L535S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0000.rowP12L535S4O0 p w inside
  · subst k
    have same : P12L535S5O0.box = b := Option.some.inj (sourceP12L535S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0000.rowP12L535S5O0 p w inside
  · subst k
    have same : P12L535S11O0.box = b := Option.some.inj (sourceP12L535S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0000.rowP12L535S11O0 p w inside
  · subst k
    have same : P12L633S0O0.box = b := Option.some.inj (sourceP12L633S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0000.rowP12L633S0O0 p w inside
  · subst k
    have same : P12L633S1O0.box = b := Option.some.inj (sourceP12L633S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0012Block0000.rowP12L633S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0012Block0000
