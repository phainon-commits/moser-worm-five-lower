import Cloud.Route.Crop.AppliedLinksPart0302Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0302Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((302,462,3,0),P302L462S3O0.box),((302,463,3,0),P302L463S3O0.box),((302,484,0,0),P302L484S0O0.box),((302,484,1,0),P302L484S1O0.box),((302,548,3,0),P302L548S3O0.box),((302,548,4,0),P302L548S4O0.box),((302,549,4,0),P302L549S4O0.box),((302,576,9,0),P302L576S9O0.box),((302,579,6,0),P302L579S6O0.box),((302,602,2,0),P302L602S2O0.box),((302,602,3,0),P302L602S3O0.box),((302,610,4,0),P302L610S4O0.box),((302,635,2,0),P302L635S2O0.box),((302,635,3,0),P302L635S3O0.box),((302,635,4,0),P302L635S4O0.box),((302,635,5,0),P302L635S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP302L462S3O0 : source (302,462,3,0) = some P302L462S3O0.box := by decide +kernel
theorem sourceP302L463S3O0 : source (302,463,3,0) = some P302L463S3O0.box := by decide +kernel
theorem sourceP302L484S0O0 : source (302,484,0,0) = some P302L484S0O0.box := by decide +kernel
theorem sourceP302L484S1O0 : source (302,484,1,0) = some P302L484S1O0.box := by decide +kernel
theorem sourceP302L548S3O0 : source (302,548,3,0) = some P302L548S3O0.box := by decide +kernel
theorem sourceP302L548S4O0 : source (302,548,4,0) = some P302L548S4O0.box := by decide +kernel
theorem sourceP302L549S4O0 : source (302,549,4,0) = some P302L549S4O0.box := by decide +kernel
theorem sourceP302L576S9O0 : source (302,576,9,0) = some P302L576S9O0.box := by decide +kernel
theorem sourceP302L579S6O0 : source (302,579,6,0) = some P302L579S6O0.box := by decide +kernel
theorem sourceP302L602S2O0 : source (302,602,2,0) = some P302L602S2O0.box := by decide +kernel
theorem sourceP302L602S3O0 : source (302,602,3,0) = some P302L602S3O0.box := by decide +kernel
theorem sourceP302L610S4O0 : source (302,610,4,0) = some P302L610S4O0.box := by decide +kernel
theorem sourceP302L635S2O0 : source (302,635,2,0) = some P302L635S2O0.box := by decide +kernel
theorem sourceP302L635S3O0 : source (302,635,3,0) = some P302L635S3O0.box := by decide +kernel
theorem sourceP302L635S4O0 : source (302,635,4,0) = some P302L635S4O0.box := by decide +kernel
theorem sourceP302L635S5O0 : source (302,635,5,0) = some P302L635S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (302,462,3,0) ∨ k = (302,463,3,0) ∨ k = (302,484,0,0) ∨ k = (302,484,1,0) ∨ k = (302,548,3,0) ∨ k = (302,548,4,0) ∨ k = (302,549,4,0) ∨ k = (302,576,9,0) ∨ k = (302,579,6,0) ∨ k = (302,602,2,0) ∨ k = (302,602,3,0) ∨ k = (302,610,4,0) ∨ k = (302,635,2,0) ∨ k = (302,635,3,0) ∨ k = (302,635,4,0) ∨ k = (302,635,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0302.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P302L462S3O0.box = b := Option.some.inj (sourceP302L462S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0002.rowP302L462S3O0 p w inside
  · subst k
    have same : P302L463S3O0.box = b := Option.some.inj (sourceP302L463S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0002.rowP302L463S3O0 p w inside
  · subst k
    have same : P302L484S0O0.box = b := Option.some.inj (sourceP302L484S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0002.rowP302L484S0O0 p w inside
  · subst k
    have same : P302L484S1O0.box = b := Option.some.inj (sourceP302L484S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0002.rowP302L484S1O0 p w inside
  · subst k
    have same : P302L548S3O0.box = b := Option.some.inj (sourceP302L548S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0002.rowP302L548S3O0 p w inside
  · subst k
    have same : P302L548S4O0.box = b := Option.some.inj (sourceP302L548S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0002.rowP302L548S4O0 p w inside
  · subst k
    have same : P302L549S4O0.box = b := Option.some.inj (sourceP302L549S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0002.rowP302L549S4O0 p w inside
  · subst k
    have same : P302L576S9O0.box = b := Option.some.inj (sourceP302L576S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0002.rowP302L576S9O0 p w inside
  · subst k
    have same : P302L579S6O0.box = b := Option.some.inj (sourceP302L579S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0002.rowP302L579S6O0 p w inside
  · subst k
    have same : P302L602S2O0.box = b := Option.some.inj (sourceP302L602S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0002.rowP302L602S2O0 p w inside
  · subst k
    have same : P302L602S3O0.box = b := Option.some.inj (sourceP302L602S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0002.rowP302L602S3O0 p w inside
  · subst k
    have same : P302L610S4O0.box = b := Option.some.inj (sourceP302L610S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0002.rowP302L610S4O0 p w inside
  · subst k
    have same : P302L635S2O0.box = b := Option.some.inj (sourceP302L635S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0002.rowP302L635S2O0 p w inside
  · subst k
    have same : P302L635S3O0.box = b := Option.some.inj (sourceP302L635S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0002.rowP302L635S3O0 p w inside
  · subst k
    have same : P302L635S4O0.box = b := Option.some.inj (sourceP302L635S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0002.rowP302L635S4O0 p w inside
  · subst k
    have same : P302L635S5O0.box = b := Option.some.inj (sourceP302L635S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0002.rowP302L635S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0302Block0002
