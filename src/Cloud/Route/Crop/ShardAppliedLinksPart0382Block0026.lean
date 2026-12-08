import Cloud.Route.Crop.AppliedLinksPart0382Block0026
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0026
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,13450,4,0),P382L13450S4O0.box),((382,13450,5,0),P382L13450S5O0.box),((382,13472,0,0),P382L13472S0O0.box),((382,13472,1,0),P382L13472S1O0.box),((382,13472,2,0),P382L13472S2O0.box),((382,13472,3,0),P382L13472S3O0.box),((382,13472,4,0),P382L13472S4O0.box),((382,13472,5,0),P382L13472S5O0.box),((382,13472,6,0),P382L13472S6O0.box),((382,13472,7,0),P382L13472S7O0.box),((382,13472,8,0),P382L13472S8O0.box),((382,13472,9,0),P382L13472S9O0.box),((382,13472,10,0),P382L13472S10O0.box),((382,13476,0,0),P382L13476S0O0.box),((382,13476,1,0),P382L13476S1O0.box),((382,13476,2,0),P382L13476S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L13450S4O0 : source (382,13450,4,0) = some P382L13450S4O0.box := by decide +kernel
theorem sourceP382L13450S5O0 : source (382,13450,5,0) = some P382L13450S5O0.box := by decide +kernel
theorem sourceP382L13472S0O0 : source (382,13472,0,0) = some P382L13472S0O0.box := by decide +kernel
theorem sourceP382L13472S1O0 : source (382,13472,1,0) = some P382L13472S1O0.box := by decide +kernel
theorem sourceP382L13472S2O0 : source (382,13472,2,0) = some P382L13472S2O0.box := by decide +kernel
theorem sourceP382L13472S3O0 : source (382,13472,3,0) = some P382L13472S3O0.box := by decide +kernel
theorem sourceP382L13472S4O0 : source (382,13472,4,0) = some P382L13472S4O0.box := by decide +kernel
theorem sourceP382L13472S5O0 : source (382,13472,5,0) = some P382L13472S5O0.box := by decide +kernel
theorem sourceP382L13472S6O0 : source (382,13472,6,0) = some P382L13472S6O0.box := by decide +kernel
theorem sourceP382L13472S7O0 : source (382,13472,7,0) = some P382L13472S7O0.box := by decide +kernel
theorem sourceP382L13472S8O0 : source (382,13472,8,0) = some P382L13472S8O0.box := by decide +kernel
theorem sourceP382L13472S9O0 : source (382,13472,9,0) = some P382L13472S9O0.box := by decide +kernel
theorem sourceP382L13472S10O0 : source (382,13472,10,0) = some P382L13472S10O0.box := by decide +kernel
theorem sourceP382L13476S0O0 : source (382,13476,0,0) = some P382L13476S0O0.box := by decide +kernel
theorem sourceP382L13476S1O0 : source (382,13476,1,0) = some P382L13476S1O0.box := by decide +kernel
theorem sourceP382L13476S2O0 : source (382,13476,2,0) = some P382L13476S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,13450,4,0) ∨ k = (382,13450,5,0) ∨ k = (382,13472,0,0) ∨ k = (382,13472,1,0) ∨ k = (382,13472,2,0) ∨ k = (382,13472,3,0) ∨ k = (382,13472,4,0) ∨ k = (382,13472,5,0) ∨ k = (382,13472,6,0) ∨ k = (382,13472,7,0) ∨ k = (382,13472,8,0) ∨ k = (382,13472,9,0) ∨ k = (382,13472,10,0) ∨ k = (382,13476,0,0) ∨ k = (382,13476,1,0) ∨ k = (382,13476,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L13450S4O0.box = b := Option.some.inj (sourceP382L13450S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0026.rowP382L13450S4O0 p w inside
  · subst k
    have same : P382L13450S5O0.box = b := Option.some.inj (sourceP382L13450S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0026.rowP382L13450S5O0 p w inside
  · subst k
    have same : P382L13472S0O0.box = b := Option.some.inj (sourceP382L13472S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0026.rowP382L13472S0O0 p w inside
  · subst k
    have same : P382L13472S1O0.box = b := Option.some.inj (sourceP382L13472S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0026.rowP382L13472S1O0 p w inside
  · subst k
    have same : P382L13472S2O0.box = b := Option.some.inj (sourceP382L13472S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0026.rowP382L13472S2O0 p w inside
  · subst k
    have same : P382L13472S3O0.box = b := Option.some.inj (sourceP382L13472S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0026.rowP382L13472S3O0 p w inside
  · subst k
    have same : P382L13472S4O0.box = b := Option.some.inj (sourceP382L13472S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0026.rowP382L13472S4O0 p w inside
  · subst k
    have same : P382L13472S5O0.box = b := Option.some.inj (sourceP382L13472S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0026.rowP382L13472S5O0 p w inside
  · subst k
    have same : P382L13472S6O0.box = b := Option.some.inj (sourceP382L13472S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0026.rowP382L13472S6O0 p w inside
  · subst k
    have same : P382L13472S7O0.box = b := Option.some.inj (sourceP382L13472S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0026.rowP382L13472S7O0 p w inside
  · subst k
    have same : P382L13472S8O0.box = b := Option.some.inj (sourceP382L13472S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0026.rowP382L13472S8O0 p w inside
  · subst k
    have same : P382L13472S9O0.box = b := Option.some.inj (sourceP382L13472S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0026.rowP382L13472S9O0 p w inside
  · subst k
    have same : P382L13472S10O0.box = b := Option.some.inj (sourceP382L13472S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0026.rowP382L13472S10O0 p w inside
  · subst k
    have same : P382L13476S0O0.box = b := Option.some.inj (sourceP382L13476S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0026.rowP382L13476S0O0 p w inside
  · subst k
    have same : P382L13476S1O0.box = b := Option.some.inj (sourceP382L13476S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0026.rowP382L13476S1O0 p w inside
  · subst k
    have same : P382L13476S2O0.box = b := Option.some.inj (sourceP382L13476S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0026.rowP382L13476S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0026
