import Cloud.Route.Crop.AppliedLinksPart0113Block0045
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0045
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,5926,1,0),P113L5926S1O0.box),((113,5926,2,0),P113L5926S2O0.box),((113,5926,3,0),P113L5926S3O0.box),((113,5969,1,0),P113L5969S1O0.box),((113,5969,2,0),P113L5969S2O0.box),((113,6037,0,0),P113L6037S0O0.box),((113,6037,1,0),P113L6037S1O0.box),((113,6037,2,0),P113L6037S2O0.box),((113,6037,3,0),P113L6037S3O0.box),((113,6074,0,0),P113L6074S0O0.box),((113,6074,1,0),P113L6074S1O0.box),((113,6178,1,0),P113L6178S1O0.box),((113,6178,2,0),P113L6178S2O0.box),((113,6187,0,0),P113L6187S0O0.box),((113,6187,1,0),P113L6187S1O0.box),((113,6187,2,0),P113L6187S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L5926S1O0 : source (113,5926,1,0) = some P113L5926S1O0.box := by decide +kernel
theorem sourceP113L5926S2O0 : source (113,5926,2,0) = some P113L5926S2O0.box := by decide +kernel
theorem sourceP113L5926S3O0 : source (113,5926,3,0) = some P113L5926S3O0.box := by decide +kernel
theorem sourceP113L5969S1O0 : source (113,5969,1,0) = some P113L5969S1O0.box := by decide +kernel
theorem sourceP113L5969S2O0 : source (113,5969,2,0) = some P113L5969S2O0.box := by decide +kernel
theorem sourceP113L6037S0O0 : source (113,6037,0,0) = some P113L6037S0O0.box := by decide +kernel
theorem sourceP113L6037S1O0 : source (113,6037,1,0) = some P113L6037S1O0.box := by decide +kernel
theorem sourceP113L6037S2O0 : source (113,6037,2,0) = some P113L6037S2O0.box := by decide +kernel
theorem sourceP113L6037S3O0 : source (113,6037,3,0) = some P113L6037S3O0.box := by decide +kernel
theorem sourceP113L6074S0O0 : source (113,6074,0,0) = some P113L6074S0O0.box := by decide +kernel
theorem sourceP113L6074S1O0 : source (113,6074,1,0) = some P113L6074S1O0.box := by decide +kernel
theorem sourceP113L6178S1O0 : source (113,6178,1,0) = some P113L6178S1O0.box := by decide +kernel
theorem sourceP113L6178S2O0 : source (113,6178,2,0) = some P113L6178S2O0.box := by decide +kernel
theorem sourceP113L6187S0O0 : source (113,6187,0,0) = some P113L6187S0O0.box := by decide +kernel
theorem sourceP113L6187S1O0 : source (113,6187,1,0) = some P113L6187S1O0.box := by decide +kernel
theorem sourceP113L6187S2O0 : source (113,6187,2,0) = some P113L6187S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,5926,1,0) ∨ k = (113,5926,2,0) ∨ k = (113,5926,3,0) ∨ k = (113,5969,1,0) ∨ k = (113,5969,2,0) ∨ k = (113,6037,0,0) ∨ k = (113,6037,1,0) ∨ k = (113,6037,2,0) ∨ k = (113,6037,3,0) ∨ k = (113,6074,0,0) ∨ k = (113,6074,1,0) ∨ k = (113,6178,1,0) ∨ k = (113,6178,2,0) ∨ k = (113,6187,0,0) ∨ k = (113,6187,1,0) ∨ k = (113,6187,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L5926S1O0.box = b := Option.some.inj (sourceP113L5926S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0045.rowP113L5926S1O0 p w inside
  · subst k
    have same : P113L5926S2O0.box = b := Option.some.inj (sourceP113L5926S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0045.rowP113L5926S2O0 p w inside
  · subst k
    have same : P113L5926S3O0.box = b := Option.some.inj (sourceP113L5926S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0045.rowP113L5926S3O0 p w inside
  · subst k
    have same : P113L5969S1O0.box = b := Option.some.inj (sourceP113L5969S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0045.rowP113L5969S1O0 p w inside
  · subst k
    have same : P113L5969S2O0.box = b := Option.some.inj (sourceP113L5969S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0045.rowP113L5969S2O0 p w inside
  · subst k
    have same : P113L6037S0O0.box = b := Option.some.inj (sourceP113L6037S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0045.rowP113L6037S0O0 p w inside
  · subst k
    have same : P113L6037S1O0.box = b := Option.some.inj (sourceP113L6037S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0045.rowP113L6037S1O0 p w inside
  · subst k
    have same : P113L6037S2O0.box = b := Option.some.inj (sourceP113L6037S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0045.rowP113L6037S2O0 p w inside
  · subst k
    have same : P113L6037S3O0.box = b := Option.some.inj (sourceP113L6037S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0045.rowP113L6037S3O0 p w inside
  · subst k
    have same : P113L6074S0O0.box = b := Option.some.inj (sourceP113L6074S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0045.rowP113L6074S0O0 p w inside
  · subst k
    have same : P113L6074S1O0.box = b := Option.some.inj (sourceP113L6074S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0045.rowP113L6074S1O0 p w inside
  · subst k
    have same : P113L6178S1O0.box = b := Option.some.inj (sourceP113L6178S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0045.rowP113L6178S1O0 p w inside
  · subst k
    have same : P113L6178S2O0.box = b := Option.some.inj (sourceP113L6178S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0045.rowP113L6178S2O0 p w inside
  · subst k
    have same : P113L6187S0O0.box = b := Option.some.inj (sourceP113L6187S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0045.rowP113L6187S0O0 p w inside
  · subst k
    have same : P113L6187S1O0.box = b := Option.some.inj (sourceP113L6187S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0045.rowP113L6187S1O0 p w inside
  · subst k
    have same : P113L6187S2O0.box = b := Option.some.inj (sourceP113L6187S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0045.rowP113L6187S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0045
