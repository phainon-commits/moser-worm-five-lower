import Cloud.Route.Crop.AppliedLinksPart0382Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,320,2,0),P382L320S2O0.box),((382,2125,3,0),P382L2125S3O0.box),((382,2163,1,0),P382L2163S1O0.box),((382,2220,0,0),P382L2220S0O0.box),((382,2220,1,0),P382L2220S1O0.box),((382,2220,4,0),P382L2220S4O0.box),((382,3654,0,0),P382L3654S0O0.box),((382,3654,1,0),P382L3654S1O0.box),((382,3654,13,0),P382L3654S13O0.box),((382,3654,14,0),P382L3654S14O0.box),((382,3670,8,0),P382L3670S8O0.box),((382,3671,12,0),P382L3671S12O0.box),((382,3672,0,0),P382L3672S0O0.box),((382,3672,1,0),P382L3672S1O0.box),((382,3674,4,0),P382L3674S4O0.box),((382,3674,5,0),P382L3674S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L320S2O0 : source (382,320,2,0) = some P382L320S2O0.box := by decide +kernel
theorem sourceP382L2125S3O0 : source (382,2125,3,0) = some P382L2125S3O0.box := by decide +kernel
theorem sourceP382L2163S1O0 : source (382,2163,1,0) = some P382L2163S1O0.box := by decide +kernel
theorem sourceP382L2220S0O0 : source (382,2220,0,0) = some P382L2220S0O0.box := by decide +kernel
theorem sourceP382L2220S1O0 : source (382,2220,1,0) = some P382L2220S1O0.box := by decide +kernel
theorem sourceP382L2220S4O0 : source (382,2220,4,0) = some P382L2220S4O0.box := by decide +kernel
theorem sourceP382L3654S0O0 : source (382,3654,0,0) = some P382L3654S0O0.box := by decide +kernel
theorem sourceP382L3654S1O0 : source (382,3654,1,0) = some P382L3654S1O0.box := by decide +kernel
theorem sourceP382L3654S13O0 : source (382,3654,13,0) = some P382L3654S13O0.box := by decide +kernel
theorem sourceP382L3654S14O0 : source (382,3654,14,0) = some P382L3654S14O0.box := by decide +kernel
theorem sourceP382L3670S8O0 : source (382,3670,8,0) = some P382L3670S8O0.box := by decide +kernel
theorem sourceP382L3671S12O0 : source (382,3671,12,0) = some P382L3671S12O0.box := by decide +kernel
theorem sourceP382L3672S0O0 : source (382,3672,0,0) = some P382L3672S0O0.box := by decide +kernel
theorem sourceP382L3672S1O0 : source (382,3672,1,0) = some P382L3672S1O0.box := by decide +kernel
theorem sourceP382L3674S4O0 : source (382,3674,4,0) = some P382L3674S4O0.box := by decide +kernel
theorem sourceP382L3674S5O0 : source (382,3674,5,0) = some P382L3674S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,320,2,0) ∨ k = (382,2125,3,0) ∨ k = (382,2163,1,0) ∨ k = (382,2220,0,0) ∨ k = (382,2220,1,0) ∨ k = (382,2220,4,0) ∨ k = (382,3654,0,0) ∨ k = (382,3654,1,0) ∨ k = (382,3654,13,0) ∨ k = (382,3654,14,0) ∨ k = (382,3670,8,0) ∨ k = (382,3671,12,0) ∨ k = (382,3672,0,0) ∨ k = (382,3672,1,0) ∨ k = (382,3674,4,0) ∨ k = (382,3674,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L320S2O0.box = b := Option.some.inj (sourceP382L320S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0003.rowP382L320S2O0 p w inside
  · subst k
    have same : P382L2125S3O0.box = b := Option.some.inj (sourceP382L2125S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0003.rowP382L2125S3O0 p w inside
  · subst k
    have same : P382L2163S1O0.box = b := Option.some.inj (sourceP382L2163S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0003.rowP382L2163S1O0 p w inside
  · subst k
    have same : P382L2220S0O0.box = b := Option.some.inj (sourceP382L2220S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0003.rowP382L2220S0O0 p w inside
  · subst k
    have same : P382L2220S1O0.box = b := Option.some.inj (sourceP382L2220S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0003.rowP382L2220S1O0 p w inside
  · subst k
    have same : P382L2220S4O0.box = b := Option.some.inj (sourceP382L2220S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0003.rowP382L2220S4O0 p w inside
  · subst k
    have same : P382L3654S0O0.box = b := Option.some.inj (sourceP382L3654S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0003.rowP382L3654S0O0 p w inside
  · subst k
    have same : P382L3654S1O0.box = b := Option.some.inj (sourceP382L3654S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0003.rowP382L3654S1O0 p w inside
  · subst k
    have same : P382L3654S13O0.box = b := Option.some.inj (sourceP382L3654S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0003.rowP382L3654S13O0 p w inside
  · subst k
    have same : P382L3654S14O0.box = b := Option.some.inj (sourceP382L3654S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0003.rowP382L3654S14O0 p w inside
  · subst k
    have same : P382L3670S8O0.box = b := Option.some.inj (sourceP382L3670S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0003.rowP382L3670S8O0 p w inside
  · subst k
    have same : P382L3671S12O0.box = b := Option.some.inj (sourceP382L3671S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0003.rowP382L3671S12O0 p w inside
  · subst k
    have same : P382L3672S0O0.box = b := Option.some.inj (sourceP382L3672S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0003.rowP382L3672S0O0 p w inside
  · subst k
    have same : P382L3672S1O0.box = b := Option.some.inj (sourceP382L3672S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0003.rowP382L3672S1O0 p w inside
  · subst k
    have same : P382L3674S4O0.box = b := Option.some.inj (sourceP382L3674S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0003.rowP382L3674S4O0 p w inside
  · subst k
    have same : P382L3674S5O0.box = b := Option.some.inj (sourceP382L3674S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0003.rowP382L3674S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0003
