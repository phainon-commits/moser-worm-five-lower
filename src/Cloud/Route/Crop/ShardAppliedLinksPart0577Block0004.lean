import Cloud.Route.Crop.AppliedLinksPart0577Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((577,434,3,0),P577L434S3O0.box),((577,436,4,0),P577L436S4O0.box),((577,438,0,0),P577L438S0O0.box),((577,438,1,0),P577L438S1O0.box),((577,439,0,0),P577L439S0O0.box),((577,439,2,0),P577L439S2O0.box),((577,441,0,0),P577L441S0O0.box),((577,441,3,0),P577L441S3O0.box),((577,443,0,0),P577L443S0O0.box),((577,443,4,0),P577L443S4O0.box),((577,444,4,0),P577L444S4O0.box),((577,447,0,0),P577L447S0O0.box),((577,447,2,0),P577L447S2O0.box),((577,448,0,0),P577L448S0O0.box),((577,448,1,0),P577L448S1O0.box),((577,448,2,0),P577L448S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP577L434S3O0 : source (577,434,3,0) = some P577L434S3O0.box := by decide +kernel
theorem sourceP577L436S4O0 : source (577,436,4,0) = some P577L436S4O0.box := by decide +kernel
theorem sourceP577L438S0O0 : source (577,438,0,0) = some P577L438S0O0.box := by decide +kernel
theorem sourceP577L438S1O0 : source (577,438,1,0) = some P577L438S1O0.box := by decide +kernel
theorem sourceP577L439S0O0 : source (577,439,0,0) = some P577L439S0O0.box := by decide +kernel
theorem sourceP577L439S2O0 : source (577,439,2,0) = some P577L439S2O0.box := by decide +kernel
theorem sourceP577L441S0O0 : source (577,441,0,0) = some P577L441S0O0.box := by decide +kernel
theorem sourceP577L441S3O0 : source (577,441,3,0) = some P577L441S3O0.box := by decide +kernel
theorem sourceP577L443S0O0 : source (577,443,0,0) = some P577L443S0O0.box := by decide +kernel
theorem sourceP577L443S4O0 : source (577,443,4,0) = some P577L443S4O0.box := by decide +kernel
theorem sourceP577L444S4O0 : source (577,444,4,0) = some P577L444S4O0.box := by decide +kernel
theorem sourceP577L447S0O0 : source (577,447,0,0) = some P577L447S0O0.box := by decide +kernel
theorem sourceP577L447S2O0 : source (577,447,2,0) = some P577L447S2O0.box := by decide +kernel
theorem sourceP577L448S0O0 : source (577,448,0,0) = some P577L448S0O0.box := by decide +kernel
theorem sourceP577L448S1O0 : source (577,448,1,0) = some P577L448S1O0.box := by decide +kernel
theorem sourceP577L448S2O0 : source (577,448,2,0) = some P577L448S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (577,434,3,0) ∨ k = (577,436,4,0) ∨ k = (577,438,0,0) ∨ k = (577,438,1,0) ∨ k = (577,439,0,0) ∨ k = (577,439,2,0) ∨ k = (577,441,0,0) ∨ k = (577,441,3,0) ∨ k = (577,443,0,0) ∨ k = (577,443,4,0) ∨ k = (577,444,4,0) ∨ k = (577,447,0,0) ∨ k = (577,447,2,0) ∨ k = (577,448,0,0) ∨ k = (577,448,1,0) ∨ k = (577,448,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0577.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P577L434S3O0.box = b := Option.some.inj (sourceP577L434S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0004.rowP577L434S3O0 p w inside
  · subst k
    have same : P577L436S4O0.box = b := Option.some.inj (sourceP577L436S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0004.rowP577L436S4O0 p w inside
  · subst k
    have same : P577L438S0O0.box = b := Option.some.inj (sourceP577L438S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0004.rowP577L438S0O0 p w inside
  · subst k
    have same : P577L438S1O0.box = b := Option.some.inj (sourceP577L438S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0004.rowP577L438S1O0 p w inside
  · subst k
    have same : P577L439S0O0.box = b := Option.some.inj (sourceP577L439S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0004.rowP577L439S0O0 p w inside
  · subst k
    have same : P577L439S2O0.box = b := Option.some.inj (sourceP577L439S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0004.rowP577L439S2O0 p w inside
  · subst k
    have same : P577L441S0O0.box = b := Option.some.inj (sourceP577L441S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0004.rowP577L441S0O0 p w inside
  · subst k
    have same : P577L441S3O0.box = b := Option.some.inj (sourceP577L441S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0004.rowP577L441S3O0 p w inside
  · subst k
    have same : P577L443S0O0.box = b := Option.some.inj (sourceP577L443S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0004.rowP577L443S0O0 p w inside
  · subst k
    have same : P577L443S4O0.box = b := Option.some.inj (sourceP577L443S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0004.rowP577L443S4O0 p w inside
  · subst k
    have same : P577L444S4O0.box = b := Option.some.inj (sourceP577L444S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0004.rowP577L444S4O0 p w inside
  · subst k
    have same : P577L447S0O0.box = b := Option.some.inj (sourceP577L447S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0004.rowP577L447S0O0 p w inside
  · subst k
    have same : P577L447S2O0.box = b := Option.some.inj (sourceP577L447S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0004.rowP577L447S2O0 p w inside
  · subst k
    have same : P577L448S0O0.box = b := Option.some.inj (sourceP577L448S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0004.rowP577L448S0O0 p w inside
  · subst k
    have same : P577L448S1O0.box = b := Option.some.inj (sourceP577L448S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0004.rowP577L448S1O0 p w inside
  · subst k
    have same : P577L448S2O0.box = b := Option.some.inj (sourceP577L448S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0004.rowP577L448S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0004
