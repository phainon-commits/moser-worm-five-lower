import Cloud.Route.Crop.AppliedLinksPart0382Block0010
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,4678,2,0),P382L4678S2O0.box),((382,4695,9,0),P382L4695S9O0.box),((382,4695,11,0),P382L4695S11O0.box),((382,4695,33,0),P382L4695S33O0.box),((382,4695,34,0),P382L4695S34O0.box),((382,4695,40,0),P382L4695S40O0.box),((382,4695,42,0),P382L4695S42O0.box),((382,5022,0,0),P382L5022S0O0.box),((382,5022,1,0),P382L5022S1O0.box),((382,5022,2,0),P382L5022S2O0.box),((382,5022,3,0),P382L5022S3O0.box),((382,5022,4,0),P382L5022S4O0.box),((382,5027,1,0),P382L5027S1O0.box),((382,5027,7,0),P382L5027S7O0.box),((382,5027,8,0),P382L5027S8O0.box),((382,5043,1,0),P382L5043S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L4678S2O0 : source (382,4678,2,0) = some P382L4678S2O0.box := by decide +kernel
theorem sourceP382L4695S9O0 : source (382,4695,9,0) = some P382L4695S9O0.box := by decide +kernel
theorem sourceP382L4695S11O0 : source (382,4695,11,0) = some P382L4695S11O0.box := by decide +kernel
theorem sourceP382L4695S33O0 : source (382,4695,33,0) = some P382L4695S33O0.box := by decide +kernel
theorem sourceP382L4695S34O0 : source (382,4695,34,0) = some P382L4695S34O0.box := by decide +kernel
theorem sourceP382L4695S40O0 : source (382,4695,40,0) = some P382L4695S40O0.box := by decide +kernel
theorem sourceP382L4695S42O0 : source (382,4695,42,0) = some P382L4695S42O0.box := by decide +kernel
theorem sourceP382L5022S0O0 : source (382,5022,0,0) = some P382L5022S0O0.box := by decide +kernel
theorem sourceP382L5022S1O0 : source (382,5022,1,0) = some P382L5022S1O0.box := by decide +kernel
theorem sourceP382L5022S2O0 : source (382,5022,2,0) = some P382L5022S2O0.box := by decide +kernel
theorem sourceP382L5022S3O0 : source (382,5022,3,0) = some P382L5022S3O0.box := by decide +kernel
theorem sourceP382L5022S4O0 : source (382,5022,4,0) = some P382L5022S4O0.box := by decide +kernel
theorem sourceP382L5027S1O0 : source (382,5027,1,0) = some P382L5027S1O0.box := by decide +kernel
theorem sourceP382L5027S7O0 : source (382,5027,7,0) = some P382L5027S7O0.box := by decide +kernel
theorem sourceP382L5027S8O0 : source (382,5027,8,0) = some P382L5027S8O0.box := by decide +kernel
theorem sourceP382L5043S1O0 : source (382,5043,1,0) = some P382L5043S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,4678,2,0) ∨ k = (382,4695,9,0) ∨ k = (382,4695,11,0) ∨ k = (382,4695,33,0) ∨ k = (382,4695,34,0) ∨ k = (382,4695,40,0) ∨ k = (382,4695,42,0) ∨ k = (382,5022,0,0) ∨ k = (382,5022,1,0) ∨ k = (382,5022,2,0) ∨ k = (382,5022,3,0) ∨ k = (382,5022,4,0) ∨ k = (382,5027,1,0) ∨ k = (382,5027,7,0) ∨ k = (382,5027,8,0) ∨ k = (382,5043,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L4678S2O0.box = b := Option.some.inj (sourceP382L4678S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0010.rowP382L4678S2O0 p w inside
  · subst k
    have same : P382L4695S9O0.box = b := Option.some.inj (sourceP382L4695S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0010.rowP382L4695S9O0 p w inside
  · subst k
    have same : P382L4695S11O0.box = b := Option.some.inj (sourceP382L4695S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0010.rowP382L4695S11O0 p w inside
  · subst k
    have same : P382L4695S33O0.box = b := Option.some.inj (sourceP382L4695S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0010.rowP382L4695S33O0 p w inside
  · subst k
    have same : P382L4695S34O0.box = b := Option.some.inj (sourceP382L4695S34O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0010.rowP382L4695S34O0 p w inside
  · subst k
    have same : P382L4695S40O0.box = b := Option.some.inj (sourceP382L4695S40O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0010.rowP382L4695S40O0 p w inside
  · subst k
    have same : P382L4695S42O0.box = b := Option.some.inj (sourceP382L4695S42O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0010.rowP382L4695S42O0 p w inside
  · subst k
    have same : P382L5022S0O0.box = b := Option.some.inj (sourceP382L5022S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0010.rowP382L5022S0O0 p w inside
  · subst k
    have same : P382L5022S1O0.box = b := Option.some.inj (sourceP382L5022S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0010.rowP382L5022S1O0 p w inside
  · subst k
    have same : P382L5022S2O0.box = b := Option.some.inj (sourceP382L5022S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0010.rowP382L5022S2O0 p w inside
  · subst k
    have same : P382L5022S3O0.box = b := Option.some.inj (sourceP382L5022S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0010.rowP382L5022S3O0 p w inside
  · subst k
    have same : P382L5022S4O0.box = b := Option.some.inj (sourceP382L5022S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0010.rowP382L5022S4O0 p w inside
  · subst k
    have same : P382L5027S1O0.box = b := Option.some.inj (sourceP382L5027S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0010.rowP382L5027S1O0 p w inside
  · subst k
    have same : P382L5027S7O0.box = b := Option.some.inj (sourceP382L5027S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0010.rowP382L5027S7O0 p w inside
  · subst k
    have same : P382L5027S8O0.box = b := Option.some.inj (sourceP382L5027S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0010.rowP382L5027S8O0 p w inside
  · subst k
    have same : P382L5043S1O0.box = b := Option.some.inj (sourceP382L5043S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0010.rowP382L5043S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0010
