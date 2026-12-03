import Cloud.Route.Crop.AppliedLinksPart0910Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0910Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((910,1202,0,0),P910L1202S0O0.box),((910,1202,1,0),P910L1202S1O0.box),((910,1202,2,0),P910L1202S2O0.box),((910,1202,3,0),P910L1202S3O0.box),((910,1202,4,0),P910L1202S4O0.box),((910,1202,5,0),P910L1202S5O0.box),((910,1202,6,0),P910L1202S6O0.box),((910,1202,7,0),P910L1202S7O0.box),((910,1202,8,0),P910L1202S8O0.box),((910,1362,0,0),P910L1362S0O0.box),((910,1362,1,0),P910L1362S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP910L1202S0O0 : source (910,1202,0,0) = some P910L1202S0O0.box := by decide +kernel
theorem sourceP910L1202S1O0 : source (910,1202,1,0) = some P910L1202S1O0.box := by decide +kernel
theorem sourceP910L1202S2O0 : source (910,1202,2,0) = some P910L1202S2O0.box := by decide +kernel
theorem sourceP910L1202S3O0 : source (910,1202,3,0) = some P910L1202S3O0.box := by decide +kernel
theorem sourceP910L1202S4O0 : source (910,1202,4,0) = some P910L1202S4O0.box := by decide +kernel
theorem sourceP910L1202S5O0 : source (910,1202,5,0) = some P910L1202S5O0.box := by decide +kernel
theorem sourceP910L1202S6O0 : source (910,1202,6,0) = some P910L1202S6O0.box := by decide +kernel
theorem sourceP910L1202S7O0 : source (910,1202,7,0) = some P910L1202S7O0.box := by decide +kernel
theorem sourceP910L1202S8O0 : source (910,1202,8,0) = some P910L1202S8O0.box := by decide +kernel
theorem sourceP910L1362S0O0 : source (910,1362,0,0) = some P910L1362S0O0.box := by decide +kernel
theorem sourceP910L1362S1O0 : source (910,1362,1,0) = some P910L1362S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (910,1202,0,0) ∨ k = (910,1202,1,0) ∨ k = (910,1202,2,0) ∨ k = (910,1202,3,0) ∨ k = (910,1202,4,0) ∨ k = (910,1202,5,0) ∨ k = (910,1202,6,0) ∨ k = (910,1202,7,0) ∨ k = (910,1202,8,0) ∨ k = (910,1362,0,0) ∨ k = (910,1362,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0910.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · subst k
    have same : P910L1202S0O0.box = b := Option.some.inj (sourceP910L1202S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0910Block0000.rowP910L1202S0O0 p w inside
  · subst k
    have same : P910L1202S1O0.box = b := Option.some.inj (sourceP910L1202S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0910Block0000.rowP910L1202S1O0 p w inside
  · subst k
    have same : P910L1202S2O0.box = b := Option.some.inj (sourceP910L1202S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0910Block0000.rowP910L1202S2O0 p w inside
  · subst k
    have same : P910L1202S3O0.box = b := Option.some.inj (sourceP910L1202S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0910Block0000.rowP910L1202S3O0 p w inside
  · subst k
    have same : P910L1202S4O0.box = b := Option.some.inj (sourceP910L1202S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0910Block0000.rowP910L1202S4O0 p w inside
  · subst k
    have same : P910L1202S5O0.box = b := Option.some.inj (sourceP910L1202S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0910Block0000.rowP910L1202S5O0 p w inside
  · subst k
    have same : P910L1202S6O0.box = b := Option.some.inj (sourceP910L1202S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0910Block0000.rowP910L1202S6O0 p w inside
  · subst k
    have same : P910L1202S7O0.box = b := Option.some.inj (sourceP910L1202S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0910Block0000.rowP910L1202S7O0 p w inside
  · subst k
    have same : P910L1202S8O0.box = b := Option.some.inj (sourceP910L1202S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0910Block0000.rowP910L1202S8O0 p w inside
  · subst k
    have same : P910L1362S0O0.box = b := Option.some.inj (sourceP910L1362S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0910Block0000.rowP910L1362S0O0 p w inside
  · subst k
    have same : P910L1362S1O0.box = b := Option.some.inj (sourceP910L1362S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0910Block0000.rowP910L1362S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0910Block0000
