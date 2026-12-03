import Cloud.Route.Crop.AppliedLinksPart0302Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0302Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((302,637,5,0),P302L637S5O0.box),((302,637,6,0),P302L637S6O0.box),((302,641,3,0),P302L641S3O0.box),((302,641,9,0),P302L641S9O0.box),((302,641,10,0),P302L641S10O0.box),((302,643,2,0),P302L643S2O0.box),((302,643,8,0),P302L643S8O0.box),((302,649,4,0),P302L649S4O0.box),((302,649,5,0),P302L649S5O0.box),((302,651,1,0),P302L651S1O0.box),((302,651,2,0),P302L651S2O0.box),((302,658,0,0),P302L658S0O0.box),((302,658,1,0),P302L658S1O0.box),((302,662,0,0),P302L662S0O0.box),((302,662,1,0),P302L662S1O0.box),((302,664,4,0),P302L664S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP302L637S5O0 : source (302,637,5,0) = some P302L637S5O0.box := by decide +kernel
theorem sourceP302L637S6O0 : source (302,637,6,0) = some P302L637S6O0.box := by decide +kernel
theorem sourceP302L641S3O0 : source (302,641,3,0) = some P302L641S3O0.box := by decide +kernel
theorem sourceP302L641S9O0 : source (302,641,9,0) = some P302L641S9O0.box := by decide +kernel
theorem sourceP302L641S10O0 : source (302,641,10,0) = some P302L641S10O0.box := by decide +kernel
theorem sourceP302L643S2O0 : source (302,643,2,0) = some P302L643S2O0.box := by decide +kernel
theorem sourceP302L643S8O0 : source (302,643,8,0) = some P302L643S8O0.box := by decide +kernel
theorem sourceP302L649S4O0 : source (302,649,4,0) = some P302L649S4O0.box := by decide +kernel
theorem sourceP302L649S5O0 : source (302,649,5,0) = some P302L649S5O0.box := by decide +kernel
theorem sourceP302L651S1O0 : source (302,651,1,0) = some P302L651S1O0.box := by decide +kernel
theorem sourceP302L651S2O0 : source (302,651,2,0) = some P302L651S2O0.box := by decide +kernel
theorem sourceP302L658S0O0 : source (302,658,0,0) = some P302L658S0O0.box := by decide +kernel
theorem sourceP302L658S1O0 : source (302,658,1,0) = some P302L658S1O0.box := by decide +kernel
theorem sourceP302L662S0O0 : source (302,662,0,0) = some P302L662S0O0.box := by decide +kernel
theorem sourceP302L662S1O0 : source (302,662,1,0) = some P302L662S1O0.box := by decide +kernel
theorem sourceP302L664S4O0 : source (302,664,4,0) = some P302L664S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (302,637,5,0) ∨ k = (302,637,6,0) ∨ k = (302,641,3,0) ∨ k = (302,641,9,0) ∨ k = (302,641,10,0) ∨ k = (302,643,2,0) ∨ k = (302,643,8,0) ∨ k = (302,649,4,0) ∨ k = (302,649,5,0) ∨ k = (302,651,1,0) ∨ k = (302,651,2,0) ∨ k = (302,658,0,0) ∨ k = (302,658,1,0) ∨ k = (302,662,0,0) ∨ k = (302,662,1,0) ∨ k = (302,664,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0302.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P302L637S5O0.box = b := Option.some.inj (sourceP302L637S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0003.rowP302L637S5O0 p w inside
  · subst k
    have same : P302L637S6O0.box = b := Option.some.inj (sourceP302L637S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0003.rowP302L637S6O0 p w inside
  · subst k
    have same : P302L641S3O0.box = b := Option.some.inj (sourceP302L641S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0003.rowP302L641S3O0 p w inside
  · subst k
    have same : P302L641S9O0.box = b := Option.some.inj (sourceP302L641S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0003.rowP302L641S9O0 p w inside
  · subst k
    have same : P302L641S10O0.box = b := Option.some.inj (sourceP302L641S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0003.rowP302L641S10O0 p w inside
  · subst k
    have same : P302L643S2O0.box = b := Option.some.inj (sourceP302L643S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0003.rowP302L643S2O0 p w inside
  · subst k
    have same : P302L643S8O0.box = b := Option.some.inj (sourceP302L643S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0003.rowP302L643S8O0 p w inside
  · subst k
    have same : P302L649S4O0.box = b := Option.some.inj (sourceP302L649S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0003.rowP302L649S4O0 p w inside
  · subst k
    have same : P302L649S5O0.box = b := Option.some.inj (sourceP302L649S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0003.rowP302L649S5O0 p w inside
  · subst k
    have same : P302L651S1O0.box = b := Option.some.inj (sourceP302L651S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0003.rowP302L651S1O0 p w inside
  · subst k
    have same : P302L651S2O0.box = b := Option.some.inj (sourceP302L651S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0003.rowP302L651S2O0 p w inside
  · subst k
    have same : P302L658S0O0.box = b := Option.some.inj (sourceP302L658S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0003.rowP302L658S0O0 p w inside
  · subst k
    have same : P302L658S1O0.box = b := Option.some.inj (sourceP302L658S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0003.rowP302L658S1O0 p w inside
  · subst k
    have same : P302L662S0O0.box = b := Option.some.inj (sourceP302L662S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0003.rowP302L662S0O0 p w inside
  · subst k
    have same : P302L662S1O0.box = b := Option.some.inj (sourceP302L662S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0003.rowP302L662S1O0 p w inside
  · subst k
    have same : P302L664S4O0.box = b := Option.some.inj (sourceP302L664S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0003.rowP302L664S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0302Block0003
