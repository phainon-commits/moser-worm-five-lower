import Cloud.Route.Crop.AppliedLinksPart0302Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0302Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((302,664,7,0),P302L664S7O0.box),((302,664,14,0),P302L664S14O0.box),((302,664,19,0),P302L664S19O0.box),((302,664,20,0),P302L664S20O0.box),((302,705,0,0),P302L705S0O0.box),((302,705,7,0),P302L705S7O0.box),((302,705,8,0),P302L705S8O0.box),((302,706,0,0),P302L706S0O0.box),((302,734,2,0),P302L734S2O0.box),((302,758,0,0),P302L758S0O0.box),((302,794,0,0),P302L794S0O0.box),((302,797,0,0),P302L797S0O0.box),((302,797,1,0),P302L797S1O0.box),((302,818,1,0),P302L818S1O0.box),((302,822,0,0),P302L822S0O0.box),((302,892,2,0),P302L892S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP302L664S7O0 : source (302,664,7,0) = some P302L664S7O0.box := by decide +kernel
theorem sourceP302L664S14O0 : source (302,664,14,0) = some P302L664S14O0.box := by decide +kernel
theorem sourceP302L664S19O0 : source (302,664,19,0) = some P302L664S19O0.box := by decide +kernel
theorem sourceP302L664S20O0 : source (302,664,20,0) = some P302L664S20O0.box := by decide +kernel
theorem sourceP302L705S0O0 : source (302,705,0,0) = some P302L705S0O0.box := by decide +kernel
theorem sourceP302L705S7O0 : source (302,705,7,0) = some P302L705S7O0.box := by decide +kernel
theorem sourceP302L705S8O0 : source (302,705,8,0) = some P302L705S8O0.box := by decide +kernel
theorem sourceP302L706S0O0 : source (302,706,0,0) = some P302L706S0O0.box := by decide +kernel
theorem sourceP302L734S2O0 : source (302,734,2,0) = some P302L734S2O0.box := by decide +kernel
theorem sourceP302L758S0O0 : source (302,758,0,0) = some P302L758S0O0.box := by decide +kernel
theorem sourceP302L794S0O0 : source (302,794,0,0) = some P302L794S0O0.box := by decide +kernel
theorem sourceP302L797S0O0 : source (302,797,0,0) = some P302L797S0O0.box := by decide +kernel
theorem sourceP302L797S1O0 : source (302,797,1,0) = some P302L797S1O0.box := by decide +kernel
theorem sourceP302L818S1O0 : source (302,818,1,0) = some P302L818S1O0.box := by decide +kernel
theorem sourceP302L822S0O0 : source (302,822,0,0) = some P302L822S0O0.box := by decide +kernel
theorem sourceP302L892S2O0 : source (302,892,2,0) = some P302L892S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (302,664,7,0) ∨ k = (302,664,14,0) ∨ k = (302,664,19,0) ∨ k = (302,664,20,0) ∨ k = (302,705,0,0) ∨ k = (302,705,7,0) ∨ k = (302,705,8,0) ∨ k = (302,706,0,0) ∨ k = (302,734,2,0) ∨ k = (302,758,0,0) ∨ k = (302,794,0,0) ∨ k = (302,797,0,0) ∨ k = (302,797,1,0) ∨ k = (302,818,1,0) ∨ k = (302,822,0,0) ∨ k = (302,892,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0302.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P302L664S7O0.box = b := Option.some.inj (sourceP302L664S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0004.rowP302L664S7O0 p w inside
  · subst k
    have same : P302L664S14O0.box = b := Option.some.inj (sourceP302L664S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0004.rowP302L664S14O0 p w inside
  · subst k
    have same : P302L664S19O0.box = b := Option.some.inj (sourceP302L664S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0004.rowP302L664S19O0 p w inside
  · subst k
    have same : P302L664S20O0.box = b := Option.some.inj (sourceP302L664S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0004.rowP302L664S20O0 p w inside
  · subst k
    have same : P302L705S0O0.box = b := Option.some.inj (sourceP302L705S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0004.rowP302L705S0O0 p w inside
  · subst k
    have same : P302L705S7O0.box = b := Option.some.inj (sourceP302L705S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0004.rowP302L705S7O0 p w inside
  · subst k
    have same : P302L705S8O0.box = b := Option.some.inj (sourceP302L705S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0004.rowP302L705S8O0 p w inside
  · subst k
    have same : P302L706S0O0.box = b := Option.some.inj (sourceP302L706S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0004.rowP302L706S0O0 p w inside
  · subst k
    have same : P302L734S2O0.box = b := Option.some.inj (sourceP302L734S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0004.rowP302L734S2O0 p w inside
  · subst k
    have same : P302L758S0O0.box = b := Option.some.inj (sourceP302L758S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0004.rowP302L758S0O0 p w inside
  · subst k
    have same : P302L794S0O0.box = b := Option.some.inj (sourceP302L794S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0004.rowP302L794S0O0 p w inside
  · subst k
    have same : P302L797S0O0.box = b := Option.some.inj (sourceP302L797S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0004.rowP302L797S0O0 p w inside
  · subst k
    have same : P302L797S1O0.box = b := Option.some.inj (sourceP302L797S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0004.rowP302L797S1O0 p w inside
  · subst k
    have same : P302L818S1O0.box = b := Option.some.inj (sourceP302L818S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0004.rowP302L818S1O0 p w inside
  · subst k
    have same : P302L822S0O0.box = b := Option.some.inj (sourceP302L822S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0004.rowP302L822S0O0 p w inside
  · subst k
    have same : P302L892S2O0.box = b := Option.some.inj (sourceP302L892S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0004.rowP302L892S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0302Block0004
