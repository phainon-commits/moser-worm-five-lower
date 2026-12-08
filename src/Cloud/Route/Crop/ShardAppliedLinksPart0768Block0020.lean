import Cloud.Route.Crop.AppliedLinksPart0768Block0020
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0020
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,14868,0,0),P768L14868S0O0.box),((768,14868,1,0),P768L14868S1O0.box),((768,14868,2,0),P768L14868S2O0.box),((768,14873,0,0),P768L14873S0O0.box),((768,14873,1,0),P768L14873S1O0.box),((768,14873,2,0),P768L14873S2O0.box),((768,14873,5,0),P768L14873S5O0.box),((768,14873,13,0),P768L14873S13O0.box),((768,14901,0,0),P768L14901S0O0.box),((768,14901,1,0),P768L14901S1O0.box),((768,14901,2,0),P768L14901S2O0.box),((768,14901,3,0),P768L14901S3O0.box),((768,14901,4,0),P768L14901S4O0.box),((768,14901,5,0),P768L14901S5O0.box),((768,14901,6,0),P768L14901S6O0.box),((768,14901,8,0),P768L14901S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L14868S0O0 : source (768,14868,0,0) = some P768L14868S0O0.box := by decide +kernel
theorem sourceP768L14868S1O0 : source (768,14868,1,0) = some P768L14868S1O0.box := by decide +kernel
theorem sourceP768L14868S2O0 : source (768,14868,2,0) = some P768L14868S2O0.box := by decide +kernel
theorem sourceP768L14873S0O0 : source (768,14873,0,0) = some P768L14873S0O0.box := by decide +kernel
theorem sourceP768L14873S1O0 : source (768,14873,1,0) = some P768L14873S1O0.box := by decide +kernel
theorem sourceP768L14873S2O0 : source (768,14873,2,0) = some P768L14873S2O0.box := by decide +kernel
theorem sourceP768L14873S5O0 : source (768,14873,5,0) = some P768L14873S5O0.box := by decide +kernel
theorem sourceP768L14873S13O0 : source (768,14873,13,0) = some P768L14873S13O0.box := by decide +kernel
theorem sourceP768L14901S0O0 : source (768,14901,0,0) = some P768L14901S0O0.box := by decide +kernel
theorem sourceP768L14901S1O0 : source (768,14901,1,0) = some P768L14901S1O0.box := by decide +kernel
theorem sourceP768L14901S2O0 : source (768,14901,2,0) = some P768L14901S2O0.box := by decide +kernel
theorem sourceP768L14901S3O0 : source (768,14901,3,0) = some P768L14901S3O0.box := by decide +kernel
theorem sourceP768L14901S4O0 : source (768,14901,4,0) = some P768L14901S4O0.box := by decide +kernel
theorem sourceP768L14901S5O0 : source (768,14901,5,0) = some P768L14901S5O0.box := by decide +kernel
theorem sourceP768L14901S6O0 : source (768,14901,6,0) = some P768L14901S6O0.box := by decide +kernel
theorem sourceP768L14901S8O0 : source (768,14901,8,0) = some P768L14901S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,14868,0,0) ∨ k = (768,14868,1,0) ∨ k = (768,14868,2,0) ∨ k = (768,14873,0,0) ∨ k = (768,14873,1,0) ∨ k = (768,14873,2,0) ∨ k = (768,14873,5,0) ∨ k = (768,14873,13,0) ∨ k = (768,14901,0,0) ∨ k = (768,14901,1,0) ∨ k = (768,14901,2,0) ∨ k = (768,14901,3,0) ∨ k = (768,14901,4,0) ∨ k = (768,14901,5,0) ∨ k = (768,14901,6,0) ∨ k = (768,14901,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L14868S0O0.box = b := Option.some.inj (sourceP768L14868S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0020.rowP768L14868S0O0 p w inside
  · subst k
    have same : P768L14868S1O0.box = b := Option.some.inj (sourceP768L14868S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0020.rowP768L14868S1O0 p w inside
  · subst k
    have same : P768L14868S2O0.box = b := Option.some.inj (sourceP768L14868S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0020.rowP768L14868S2O0 p w inside
  · subst k
    have same : P768L14873S0O0.box = b := Option.some.inj (sourceP768L14873S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0020.rowP768L14873S0O0 p w inside
  · subst k
    have same : P768L14873S1O0.box = b := Option.some.inj (sourceP768L14873S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0020.rowP768L14873S1O0 p w inside
  · subst k
    have same : P768L14873S2O0.box = b := Option.some.inj (sourceP768L14873S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0020.rowP768L14873S2O0 p w inside
  · subst k
    have same : P768L14873S5O0.box = b := Option.some.inj (sourceP768L14873S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0020.rowP768L14873S5O0 p w inside
  · subst k
    have same : P768L14873S13O0.box = b := Option.some.inj (sourceP768L14873S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0020.rowP768L14873S13O0 p w inside
  · subst k
    have same : P768L14901S0O0.box = b := Option.some.inj (sourceP768L14901S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0020.rowP768L14901S0O0 p w inside
  · subst k
    have same : P768L14901S1O0.box = b := Option.some.inj (sourceP768L14901S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0020.rowP768L14901S1O0 p w inside
  · subst k
    have same : P768L14901S2O0.box = b := Option.some.inj (sourceP768L14901S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0020.rowP768L14901S2O0 p w inside
  · subst k
    have same : P768L14901S3O0.box = b := Option.some.inj (sourceP768L14901S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0020.rowP768L14901S3O0 p w inside
  · subst k
    have same : P768L14901S4O0.box = b := Option.some.inj (sourceP768L14901S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0020.rowP768L14901S4O0 p w inside
  · subst k
    have same : P768L14901S5O0.box = b := Option.some.inj (sourceP768L14901S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0020.rowP768L14901S5O0 p w inside
  · subst k
    have same : P768L14901S6O0.box = b := Option.some.inj (sourceP768L14901S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0020.rowP768L14901S6O0 p w inside
  · subst k
    have same : P768L14901S8O0.box = b := Option.some.inj (sourceP768L14901S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0020.rowP768L14901S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0020
