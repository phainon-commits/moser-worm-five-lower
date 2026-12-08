import Cloud.Route.Crop.AppliedLinksPart0768Block0120
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0120
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27540,0,0),P768L27540S0O0.box),((768,27540,2,0),P768L27540S2O0.box),((768,27540,3,0),P768L27540S3O0.box),((768,27540,5,0),P768L27540S5O0.box),((768,27543,0,0),P768L27543S0O0.box),((768,27543,1,0),P768L27543S1O0.box),((768,27544,4,0),P768L27544S4O0.box),((768,27547,0,0),P768L27547S0O0.box),((768,27547,1,0),P768L27547S1O0.box),((768,27547,2,0),P768L27547S2O0.box),((768,27547,3,0),P768L27547S3O0.box),((768,27547,4,0),P768L27547S4O0.box),((768,27547,5,0),P768L27547S5O0.box),((768,27547,6,0),P768L27547S6O0.box),((768,27547,7,0),P768L27547S7O0.box),((768,27547,8,0),P768L27547S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27540S0O0 : source (768,27540,0,0) = some P768L27540S0O0.box := by decide +kernel
theorem sourceP768L27540S2O0 : source (768,27540,2,0) = some P768L27540S2O0.box := by decide +kernel
theorem sourceP768L27540S3O0 : source (768,27540,3,0) = some P768L27540S3O0.box := by decide +kernel
theorem sourceP768L27540S5O0 : source (768,27540,5,0) = some P768L27540S5O0.box := by decide +kernel
theorem sourceP768L27543S0O0 : source (768,27543,0,0) = some P768L27543S0O0.box := by decide +kernel
theorem sourceP768L27543S1O0 : source (768,27543,1,0) = some P768L27543S1O0.box := by decide +kernel
theorem sourceP768L27544S4O0 : source (768,27544,4,0) = some P768L27544S4O0.box := by decide +kernel
theorem sourceP768L27547S0O0 : source (768,27547,0,0) = some P768L27547S0O0.box := by decide +kernel
theorem sourceP768L27547S1O0 : source (768,27547,1,0) = some P768L27547S1O0.box := by decide +kernel
theorem sourceP768L27547S2O0 : source (768,27547,2,0) = some P768L27547S2O0.box := by decide +kernel
theorem sourceP768L27547S3O0 : source (768,27547,3,0) = some P768L27547S3O0.box := by decide +kernel
theorem sourceP768L27547S4O0 : source (768,27547,4,0) = some P768L27547S4O0.box := by decide +kernel
theorem sourceP768L27547S5O0 : source (768,27547,5,0) = some P768L27547S5O0.box := by decide +kernel
theorem sourceP768L27547S6O0 : source (768,27547,6,0) = some P768L27547S6O0.box := by decide +kernel
theorem sourceP768L27547S7O0 : source (768,27547,7,0) = some P768L27547S7O0.box := by decide +kernel
theorem sourceP768L27547S8O0 : source (768,27547,8,0) = some P768L27547S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27540,0,0) ∨ k = (768,27540,2,0) ∨ k = (768,27540,3,0) ∨ k = (768,27540,5,0) ∨ k = (768,27543,0,0) ∨ k = (768,27543,1,0) ∨ k = (768,27544,4,0) ∨ k = (768,27547,0,0) ∨ k = (768,27547,1,0) ∨ k = (768,27547,2,0) ∨ k = (768,27547,3,0) ∨ k = (768,27547,4,0) ∨ k = (768,27547,5,0) ∨ k = (768,27547,6,0) ∨ k = (768,27547,7,0) ∨ k = (768,27547,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27540S0O0.box = b := Option.some.inj (sourceP768L27540S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0120.rowP768L27540S0O0 p w inside
  · subst k
    have same : P768L27540S2O0.box = b := Option.some.inj (sourceP768L27540S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0120.rowP768L27540S2O0 p w inside
  · subst k
    have same : P768L27540S3O0.box = b := Option.some.inj (sourceP768L27540S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0120.rowP768L27540S3O0 p w inside
  · subst k
    have same : P768L27540S5O0.box = b := Option.some.inj (sourceP768L27540S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0120.rowP768L27540S5O0 p w inside
  · subst k
    have same : P768L27543S0O0.box = b := Option.some.inj (sourceP768L27543S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0120.rowP768L27543S0O0 p w inside
  · subst k
    have same : P768L27543S1O0.box = b := Option.some.inj (sourceP768L27543S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0120.rowP768L27543S1O0 p w inside
  · subst k
    have same : P768L27544S4O0.box = b := Option.some.inj (sourceP768L27544S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0120.rowP768L27544S4O0 p w inside
  · subst k
    have same : P768L27547S0O0.box = b := Option.some.inj (sourceP768L27547S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0120.rowP768L27547S0O0 p w inside
  · subst k
    have same : P768L27547S1O0.box = b := Option.some.inj (sourceP768L27547S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0120.rowP768L27547S1O0 p w inside
  · subst k
    have same : P768L27547S2O0.box = b := Option.some.inj (sourceP768L27547S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0120.rowP768L27547S2O0 p w inside
  · subst k
    have same : P768L27547S3O0.box = b := Option.some.inj (sourceP768L27547S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0120.rowP768L27547S3O0 p w inside
  · subst k
    have same : P768L27547S4O0.box = b := Option.some.inj (sourceP768L27547S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0120.rowP768L27547S4O0 p w inside
  · subst k
    have same : P768L27547S5O0.box = b := Option.some.inj (sourceP768L27547S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0120.rowP768L27547S5O0 p w inside
  · subst k
    have same : P768L27547S6O0.box = b := Option.some.inj (sourceP768L27547S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0120.rowP768L27547S6O0 p w inside
  · subst k
    have same : P768L27547S7O0.box = b := Option.some.inj (sourceP768L27547S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0120.rowP768L27547S7O0 p w inside
  · subst k
    have same : P768L27547S8O0.box = b := Option.some.inj (sourceP768L27547S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0120.rowP768L27547S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0120
