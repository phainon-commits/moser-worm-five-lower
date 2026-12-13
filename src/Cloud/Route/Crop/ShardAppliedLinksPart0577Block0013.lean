import Cloud.Route.Crop.AppliedLinksPart0577Block0013
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((577,855,3,0),P577L855S3O0.box),((577,855,4,0),P577L855S4O0.box),((577,855,5,0),P577L855S5O0.box),((577,855,6,0),P577L855S6O0.box),((577,855,7,0),P577L855S7O0.box),((577,855,8,0),P577L855S8O0.box),((577,855,9,0),P577L855S9O0.box),((577,855,10,0),P577L855S10O0.box),((577,855,11,0),P577L855S11O0.box),((577,855,12,0),P577L855S12O0.box),((577,855,13,0),P577L855S13O0.box),((577,857,0,0),P577L857S0O0.box),((577,858,0,0),P577L858S0O0.box),((577,858,1,0),P577L858S1O0.box),((577,858,2,0),P577L858S2O0.box),((577,858,3,0),P577L858S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP577L855S3O0 : source (577,855,3,0) = some P577L855S3O0.box := rfl
theorem sourceP577L855S4O0 : source (577,855,4,0) = some P577L855S4O0.box := rfl
theorem sourceP577L855S5O0 : source (577,855,5,0) = some P577L855S5O0.box := rfl
theorem sourceP577L855S6O0 : source (577,855,6,0) = some P577L855S6O0.box := rfl
theorem sourceP577L855S7O0 : source (577,855,7,0) = some P577L855S7O0.box := rfl
theorem sourceP577L855S8O0 : source (577,855,8,0) = some P577L855S8O0.box := rfl
theorem sourceP577L855S9O0 : source (577,855,9,0) = some P577L855S9O0.box := rfl
theorem sourceP577L855S10O0 : source (577,855,10,0) = some P577L855S10O0.box := rfl
theorem sourceP577L855S11O0 : source (577,855,11,0) = some P577L855S11O0.box := rfl
theorem sourceP577L855S12O0 : source (577,855,12,0) = some P577L855S12O0.box := rfl
theorem sourceP577L855S13O0 : source (577,855,13,0) = some P577L855S13O0.box := rfl
theorem sourceP577L857S0O0 : source (577,857,0,0) = some P577L857S0O0.box := rfl
theorem sourceP577L858S0O0 : source (577,858,0,0) = some P577L858S0O0.box := rfl
theorem sourceP577L858S1O0 : source (577,858,1,0) = some P577L858S1O0.box := rfl
theorem sourceP577L858S2O0 : source (577,858,2,0) = some P577L858S2O0.box := rfl
theorem sourceP577L858S3O0 : source (577,858,3,0) = some P577L858S3O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (577,855,3,0) ∨ k = (577,855,4,0) ∨ k = (577,855,5,0) ∨ k = (577,855,6,0) ∨ k = (577,855,7,0) ∨ k = (577,855,8,0) ∨ k = (577,855,9,0) ∨ k = (577,855,10,0) ∨ k = (577,855,11,0) ∨ k = (577,855,12,0) ∨ k = (577,855,13,0) ∨ k = (577,857,0,0) ∨ k = (577,858,0,0) ∨ k = (577,858,1,0) ∨ k = (577,858,2,0) ∨ k = (577,858,3,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0577.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P577L855S3O0.box = b := Option.some.inj (sourceP577L855S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0013.rowP577L855S3O0 p w inside
  · subst k
    have same : P577L855S4O0.box = b := Option.some.inj (sourceP577L855S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0013.rowP577L855S4O0 p w inside
  · subst k
    have same : P577L855S5O0.box = b := Option.some.inj (sourceP577L855S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0013.rowP577L855S5O0 p w inside
  · subst k
    have same : P577L855S6O0.box = b := Option.some.inj (sourceP577L855S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0013.rowP577L855S6O0 p w inside
  · subst k
    have same : P577L855S7O0.box = b := Option.some.inj (sourceP577L855S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0013.rowP577L855S7O0 p w inside
  · subst k
    have same : P577L855S8O0.box = b := Option.some.inj (sourceP577L855S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0013.rowP577L855S8O0 p w inside
  · subst k
    have same : P577L855S9O0.box = b := Option.some.inj (sourceP577L855S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0013.rowP577L855S9O0 p w inside
  · subst k
    have same : P577L855S10O0.box = b := Option.some.inj (sourceP577L855S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0013.rowP577L855S10O0 p w inside
  · subst k
    have same : P577L855S11O0.box = b := Option.some.inj (sourceP577L855S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0013.rowP577L855S11O0 p w inside
  · subst k
    have same : P577L855S12O0.box = b := Option.some.inj (sourceP577L855S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0013.rowP577L855S12O0 p w inside
  · subst k
    have same : P577L855S13O0.box = b := Option.some.inj (sourceP577L855S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0013.rowP577L855S13O0 p w inside
  · subst k
    have same : P577L857S0O0.box = b := Option.some.inj (sourceP577L857S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0013.rowP577L857S0O0 p w inside
  · subst k
    have same : P577L858S0O0.box = b := Option.some.inj (sourceP577L858S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0013.rowP577L858S0O0 p w inside
  · subst k
    have same : P577L858S1O0.box = b := Option.some.inj (sourceP577L858S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0013.rowP577L858S1O0 p w inside
  · subst k
    have same : P577L858S2O0.box = b := Option.some.inj (sourceP577L858S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0013.rowP577L858S2O0 p w inside
  · subst k
    have same : P577L858S3O0.box = b := Option.some.inj (sourceP577L858S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0013.rowP577L858S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0013
