import Cloud.Route.Crop.AppliedLinksPart0577Block0016
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0016
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((577,864,0,0),P577L864S0O0.box),((577,864,1,0),P577L864S1O0.box),((577,864,2,0),P577L864S2O0.box),((577,864,3,0),P577L864S3O0.box),((577,865,0,0),P577L865S0O0.box),((577,865,1,0),P577L865S1O0.box),((577,866,0,0),P577L866S0O0.box),((577,866,1,0),P577L866S1O0.box),((577,1020,13,0),P577L1020S13O0.box),((577,1023,7,0),P577L1023S7O0.box),((577,1023,8,0),P577L1023S8O0.box),((577,1023,11,0),P577L1023S11O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP577L864S0O0 : source (577,864,0,0) = some P577L864S0O0.box := by decide +kernel
theorem sourceP577L864S1O0 : source (577,864,1,0) = some P577L864S1O0.box := by decide +kernel
theorem sourceP577L864S2O0 : source (577,864,2,0) = some P577L864S2O0.box := by decide +kernel
theorem sourceP577L864S3O0 : source (577,864,3,0) = some P577L864S3O0.box := by decide +kernel
theorem sourceP577L865S0O0 : source (577,865,0,0) = some P577L865S0O0.box := by decide +kernel
theorem sourceP577L865S1O0 : source (577,865,1,0) = some P577L865S1O0.box := by decide +kernel
theorem sourceP577L866S0O0 : source (577,866,0,0) = some P577L866S0O0.box := by decide +kernel
theorem sourceP577L866S1O0 : source (577,866,1,0) = some P577L866S1O0.box := by decide +kernel
theorem sourceP577L1020S13O0 : source (577,1020,13,0) = some P577L1020S13O0.box := by decide +kernel
theorem sourceP577L1023S7O0 : source (577,1023,7,0) = some P577L1023S7O0.box := by decide +kernel
theorem sourceP577L1023S8O0 : source (577,1023,8,0) = some P577L1023S8O0.box := by decide +kernel
theorem sourceP577L1023S11O0 : source (577,1023,11,0) = some P577L1023S11O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (577,864,0,0) ∨ k = (577,864,1,0) ∨ k = (577,864,2,0) ∨ k = (577,864,3,0) ∨ k = (577,865,0,0) ∨ k = (577,865,1,0) ∨ k = (577,866,0,0) ∨ k = (577,866,1,0) ∨ k = (577,1020,13,0) ∨ k = (577,1023,7,0) ∨ k = (577,1023,8,0) ∨ k = (577,1023,11,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0577.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · subst k
    have same : P577L864S0O0.box = b := Option.some.inj (sourceP577L864S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0016.rowP577L864S0O0 p w inside
  · subst k
    have same : P577L864S1O0.box = b := Option.some.inj (sourceP577L864S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0016.rowP577L864S1O0 p w inside
  · subst k
    have same : P577L864S2O0.box = b := Option.some.inj (sourceP577L864S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0016.rowP577L864S2O0 p w inside
  · subst k
    have same : P577L864S3O0.box = b := Option.some.inj (sourceP577L864S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0016.rowP577L864S3O0 p w inside
  · subst k
    have same : P577L865S0O0.box = b := Option.some.inj (sourceP577L865S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0016.rowP577L865S0O0 p w inside
  · subst k
    have same : P577L865S1O0.box = b := Option.some.inj (sourceP577L865S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0016.rowP577L865S1O0 p w inside
  · subst k
    have same : P577L866S0O0.box = b := Option.some.inj (sourceP577L866S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0016.rowP577L866S0O0 p w inside
  · subst k
    have same : P577L866S1O0.box = b := Option.some.inj (sourceP577L866S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0016.rowP577L866S1O0 p w inside
  · subst k
    have same : P577L1020S13O0.box = b := Option.some.inj (sourceP577L1020S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0016.rowP577L1020S13O0 p w inside
  · subst k
    have same : P577L1023S7O0.box = b := Option.some.inj (sourceP577L1023S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0016.rowP577L1023S7O0 p w inside
  · subst k
    have same : P577L1023S8O0.box = b := Option.some.inj (sourceP577L1023S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0016.rowP577L1023S8O0 p w inside
  · subst k
    have same : P577L1023S11O0.box = b := Option.some.inj (sourceP577L1023S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0016.rowP577L1023S11O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0016
