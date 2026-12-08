import Cloud.Route.Crop.AppliedLinksPart0270Block0018
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0018
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,7930,0,0),P270L7930S0O0.box),((270,7930,1,0),P270L7930S1O0.box),((270,7930,3,0),P270L7930S3O0.box),((270,7930,4,0),P270L7930S4O0.box),((270,7932,1,0),P270L7932S1O0.box),((270,7932,2,0),P270L7932S2O0.box),((270,7932,3,0),P270L7932S3O0.box),((270,7932,4,0),P270L7932S4O0.box),((270,7932,5,0),P270L7932S5O0.box),((270,7932,7,0),P270L7932S7O0.box),((270,7933,1,0),P270L7933S1O0.box),((270,7933,2,0),P270L7933S2O0.box),((270,7933,3,0),P270L7933S3O0.box),((270,7933,4,0),P270L7933S4O0.box),((270,7933,5,0),P270L7933S5O0.box),((270,7933,6,0),P270L7933S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L7930S0O0 : source (270,7930,0,0) = some P270L7930S0O0.box := by decide +kernel
theorem sourceP270L7930S1O0 : source (270,7930,1,0) = some P270L7930S1O0.box := by decide +kernel
theorem sourceP270L7930S3O0 : source (270,7930,3,0) = some P270L7930S3O0.box := by decide +kernel
theorem sourceP270L7930S4O0 : source (270,7930,4,0) = some P270L7930S4O0.box := by decide +kernel
theorem sourceP270L7932S1O0 : source (270,7932,1,0) = some P270L7932S1O0.box := by decide +kernel
theorem sourceP270L7932S2O0 : source (270,7932,2,0) = some P270L7932S2O0.box := by decide +kernel
theorem sourceP270L7932S3O0 : source (270,7932,3,0) = some P270L7932S3O0.box := by decide +kernel
theorem sourceP270L7932S4O0 : source (270,7932,4,0) = some P270L7932S4O0.box := by decide +kernel
theorem sourceP270L7932S5O0 : source (270,7932,5,0) = some P270L7932S5O0.box := by decide +kernel
theorem sourceP270L7932S7O0 : source (270,7932,7,0) = some P270L7932S7O0.box := by decide +kernel
theorem sourceP270L7933S1O0 : source (270,7933,1,0) = some P270L7933S1O0.box := by decide +kernel
theorem sourceP270L7933S2O0 : source (270,7933,2,0) = some P270L7933S2O0.box := by decide +kernel
theorem sourceP270L7933S3O0 : source (270,7933,3,0) = some P270L7933S3O0.box := by decide +kernel
theorem sourceP270L7933S4O0 : source (270,7933,4,0) = some P270L7933S4O0.box := by decide +kernel
theorem sourceP270L7933S5O0 : source (270,7933,5,0) = some P270L7933S5O0.box := by decide +kernel
theorem sourceP270L7933S6O0 : source (270,7933,6,0) = some P270L7933S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,7930,0,0) ∨ k = (270,7930,1,0) ∨ k = (270,7930,3,0) ∨ k = (270,7930,4,0) ∨ k = (270,7932,1,0) ∨ k = (270,7932,2,0) ∨ k = (270,7932,3,0) ∨ k = (270,7932,4,0) ∨ k = (270,7932,5,0) ∨ k = (270,7932,7,0) ∨ k = (270,7933,1,0) ∨ k = (270,7933,2,0) ∨ k = (270,7933,3,0) ∨ k = (270,7933,4,0) ∨ k = (270,7933,5,0) ∨ k = (270,7933,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L7930S0O0.box = b := Option.some.inj (sourceP270L7930S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0018.rowP270L7930S0O0 p w inside
  · subst k
    have same : P270L7930S1O0.box = b := Option.some.inj (sourceP270L7930S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0018.rowP270L7930S1O0 p w inside
  · subst k
    have same : P270L7930S3O0.box = b := Option.some.inj (sourceP270L7930S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0018.rowP270L7930S3O0 p w inside
  · subst k
    have same : P270L7930S4O0.box = b := Option.some.inj (sourceP270L7930S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0018.rowP270L7930S4O0 p w inside
  · subst k
    have same : P270L7932S1O0.box = b := Option.some.inj (sourceP270L7932S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0018.rowP270L7932S1O0 p w inside
  · subst k
    have same : P270L7932S2O0.box = b := Option.some.inj (sourceP270L7932S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0018.rowP270L7932S2O0 p w inside
  · subst k
    have same : P270L7932S3O0.box = b := Option.some.inj (sourceP270L7932S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0018.rowP270L7932S3O0 p w inside
  · subst k
    have same : P270L7932S4O0.box = b := Option.some.inj (sourceP270L7932S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0018.rowP270L7932S4O0 p w inside
  · subst k
    have same : P270L7932S5O0.box = b := Option.some.inj (sourceP270L7932S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0018.rowP270L7932S5O0 p w inside
  · subst k
    have same : P270L7932S7O0.box = b := Option.some.inj (sourceP270L7932S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0018.rowP270L7932S7O0 p w inside
  · subst k
    have same : P270L7933S1O0.box = b := Option.some.inj (sourceP270L7933S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0018.rowP270L7933S1O0 p w inside
  · subst k
    have same : P270L7933S2O0.box = b := Option.some.inj (sourceP270L7933S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0018.rowP270L7933S2O0 p w inside
  · subst k
    have same : P270L7933S3O0.box = b := Option.some.inj (sourceP270L7933S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0018.rowP270L7933S3O0 p w inside
  · subst k
    have same : P270L7933S4O0.box = b := Option.some.inj (sourceP270L7933S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0018.rowP270L7933S4O0 p w inside
  · subst k
    have same : P270L7933S5O0.box = b := Option.some.inj (sourceP270L7933S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0018.rowP270L7933S5O0 p w inside
  · subst k
    have same : P270L7933S6O0.box = b := Option.some.inj (sourceP270L7933S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0018.rowP270L7933S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0018
