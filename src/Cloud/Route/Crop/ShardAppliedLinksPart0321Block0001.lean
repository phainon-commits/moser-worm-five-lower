import Cloud.Route.Crop.AppliedLinksPart0321Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0321Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((321,237,0,0),P321L237S0O0.box),((321,238,0,0),P321L238S0O0.box),((321,245,0,0),P321L245S0O0.box),((321,245,1,0),P321L245S1O0.box),((321,245,2,0),P321L245S2O0.box),((321,245,3,0),P321L245S3O0.box),((321,245,4,0),P321L245S4O0.box),((321,245,5,0),P321L245S5O0.box),((321,245,6,0),P321L245S6O0.box),((321,245,7,0),P321L245S7O0.box),((321,245,8,0),P321L245S8O0.box),((321,248,0,0),P321L248S0O0.box),((321,248,4,0),P321L248S4O0.box),((321,248,5,0),P321L248S5O0.box),((321,248,6,0),P321L248S6O0.box),((321,249,3,0),P321L249S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP321L237S0O0 : source (321,237,0,0) = some P321L237S0O0.box := by decide +kernel
theorem sourceP321L238S0O0 : source (321,238,0,0) = some P321L238S0O0.box := by decide +kernel
theorem sourceP321L245S0O0 : source (321,245,0,0) = some P321L245S0O0.box := by decide +kernel
theorem sourceP321L245S1O0 : source (321,245,1,0) = some P321L245S1O0.box := by decide +kernel
theorem sourceP321L245S2O0 : source (321,245,2,0) = some P321L245S2O0.box := by decide +kernel
theorem sourceP321L245S3O0 : source (321,245,3,0) = some P321L245S3O0.box := by decide +kernel
theorem sourceP321L245S4O0 : source (321,245,4,0) = some P321L245S4O0.box := by decide +kernel
theorem sourceP321L245S5O0 : source (321,245,5,0) = some P321L245S5O0.box := by decide +kernel
theorem sourceP321L245S6O0 : source (321,245,6,0) = some P321L245S6O0.box := by decide +kernel
theorem sourceP321L245S7O0 : source (321,245,7,0) = some P321L245S7O0.box := by decide +kernel
theorem sourceP321L245S8O0 : source (321,245,8,0) = some P321L245S8O0.box := by decide +kernel
theorem sourceP321L248S0O0 : source (321,248,0,0) = some P321L248S0O0.box := by decide +kernel
theorem sourceP321L248S4O0 : source (321,248,4,0) = some P321L248S4O0.box := by decide +kernel
theorem sourceP321L248S5O0 : source (321,248,5,0) = some P321L248S5O0.box := by decide +kernel
theorem sourceP321L248S6O0 : source (321,248,6,0) = some P321L248S6O0.box := by decide +kernel
theorem sourceP321L249S3O0 : source (321,249,3,0) = some P321L249S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (321,237,0,0) ∨ k = (321,238,0,0) ∨ k = (321,245,0,0) ∨ k = (321,245,1,0) ∨ k = (321,245,2,0) ∨ k = (321,245,3,0) ∨ k = (321,245,4,0) ∨ k = (321,245,5,0) ∨ k = (321,245,6,0) ∨ k = (321,245,7,0) ∨ k = (321,245,8,0) ∨ k = (321,248,0,0) ∨ k = (321,248,4,0) ∨ k = (321,248,5,0) ∨ k = (321,248,6,0) ∨ k = (321,249,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0321.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P321L237S0O0.box = b := Option.some.inj (sourceP321L237S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0001.rowP321L237S0O0 p w inside
  · subst k
    have same : P321L238S0O0.box = b := Option.some.inj (sourceP321L238S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0001.rowP321L238S0O0 p w inside
  · subst k
    have same : P321L245S0O0.box = b := Option.some.inj (sourceP321L245S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0001.rowP321L245S0O0 p w inside
  · subst k
    have same : P321L245S1O0.box = b := Option.some.inj (sourceP321L245S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0001.rowP321L245S1O0 p w inside
  · subst k
    have same : P321L245S2O0.box = b := Option.some.inj (sourceP321L245S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0001.rowP321L245S2O0 p w inside
  · subst k
    have same : P321L245S3O0.box = b := Option.some.inj (sourceP321L245S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0001.rowP321L245S3O0 p w inside
  · subst k
    have same : P321L245S4O0.box = b := Option.some.inj (sourceP321L245S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0001.rowP321L245S4O0 p w inside
  · subst k
    have same : P321L245S5O0.box = b := Option.some.inj (sourceP321L245S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0001.rowP321L245S5O0 p w inside
  · subst k
    have same : P321L245S6O0.box = b := Option.some.inj (sourceP321L245S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0001.rowP321L245S6O0 p w inside
  · subst k
    have same : P321L245S7O0.box = b := Option.some.inj (sourceP321L245S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0001.rowP321L245S7O0 p w inside
  · subst k
    have same : P321L245S8O0.box = b := Option.some.inj (sourceP321L245S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0001.rowP321L245S8O0 p w inside
  · subst k
    have same : P321L248S0O0.box = b := Option.some.inj (sourceP321L248S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0001.rowP321L248S0O0 p w inside
  · subst k
    have same : P321L248S4O0.box = b := Option.some.inj (sourceP321L248S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0001.rowP321L248S4O0 p w inside
  · subst k
    have same : P321L248S5O0.box = b := Option.some.inj (sourceP321L248S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0001.rowP321L248S5O0 p w inside
  · subst k
    have same : P321L248S6O0.box = b := Option.some.inj (sourceP321L248S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0001.rowP321L248S6O0 p w inside
  · subst k
    have same : P321L249S3O0.box = b := Option.some.inj (sourceP321L249S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0321Block0001.rowP321L249S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0321Block0001
