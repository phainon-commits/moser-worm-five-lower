import Cloud.Route.Crop.AppliedLinksPart0768Block0032
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0032
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,18930,5,0),P768L18930S5O0.box),((768,18930,6,0),P768L18930S6O0.box),((768,18930,7,0),P768L18930S7O0.box),((768,18955,0,0),P768L18955S0O0.box),((768,18964,3,0),P768L18964S3O0.box),((768,18964,4,0),P768L18964S4O0.box),((768,19076,0,0),P768L19076S0O0.box),((768,19076,1,0),P768L19076S1O0.box),((768,19076,2,0),P768L19076S2O0.box),((768,19076,7,0),P768L19076S7O0.box),((768,19076,8,0),P768L19076S8O0.box),((768,19076,9,0),P768L19076S9O0.box),((768,19076,10,0),P768L19076S10O0.box),((768,19076,13,0),P768L19076S13O0.box),((768,19076,14,0),P768L19076S14O0.box),((768,19076,15,0),P768L19076S15O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L18930S5O0 : source (768,18930,5,0) = some P768L18930S5O0.box := by decide +kernel
theorem sourceP768L18930S6O0 : source (768,18930,6,0) = some P768L18930S6O0.box := by decide +kernel
theorem sourceP768L18930S7O0 : source (768,18930,7,0) = some P768L18930S7O0.box := by decide +kernel
theorem sourceP768L18955S0O0 : source (768,18955,0,0) = some P768L18955S0O0.box := by decide +kernel
theorem sourceP768L18964S3O0 : source (768,18964,3,0) = some P768L18964S3O0.box := by decide +kernel
theorem sourceP768L18964S4O0 : source (768,18964,4,0) = some P768L18964S4O0.box := by decide +kernel
theorem sourceP768L19076S0O0 : source (768,19076,0,0) = some P768L19076S0O0.box := by decide +kernel
theorem sourceP768L19076S1O0 : source (768,19076,1,0) = some P768L19076S1O0.box := by decide +kernel
theorem sourceP768L19076S2O0 : source (768,19076,2,0) = some P768L19076S2O0.box := by decide +kernel
theorem sourceP768L19076S7O0 : source (768,19076,7,0) = some P768L19076S7O0.box := by decide +kernel
theorem sourceP768L19076S8O0 : source (768,19076,8,0) = some P768L19076S8O0.box := by decide +kernel
theorem sourceP768L19076S9O0 : source (768,19076,9,0) = some P768L19076S9O0.box := by decide +kernel
theorem sourceP768L19076S10O0 : source (768,19076,10,0) = some P768L19076S10O0.box := by decide +kernel
theorem sourceP768L19076S13O0 : source (768,19076,13,0) = some P768L19076S13O0.box := by decide +kernel
theorem sourceP768L19076S14O0 : source (768,19076,14,0) = some P768L19076S14O0.box := by decide +kernel
theorem sourceP768L19076S15O0 : source (768,19076,15,0) = some P768L19076S15O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,18930,5,0) ∨ k = (768,18930,6,0) ∨ k = (768,18930,7,0) ∨ k = (768,18955,0,0) ∨ k = (768,18964,3,0) ∨ k = (768,18964,4,0) ∨ k = (768,19076,0,0) ∨ k = (768,19076,1,0) ∨ k = (768,19076,2,0) ∨ k = (768,19076,7,0) ∨ k = (768,19076,8,0) ∨ k = (768,19076,9,0) ∨ k = (768,19076,10,0) ∨ k = (768,19076,13,0) ∨ k = (768,19076,14,0) ∨ k = (768,19076,15,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L18930S5O0.box = b := Option.some.inj (sourceP768L18930S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0032.rowP768L18930S5O0 p w inside
  · subst k
    have same : P768L18930S6O0.box = b := Option.some.inj (sourceP768L18930S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0032.rowP768L18930S6O0 p w inside
  · subst k
    have same : P768L18930S7O0.box = b := Option.some.inj (sourceP768L18930S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0032.rowP768L18930S7O0 p w inside
  · subst k
    have same : P768L18955S0O0.box = b := Option.some.inj (sourceP768L18955S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0032.rowP768L18955S0O0 p w inside
  · subst k
    have same : P768L18964S3O0.box = b := Option.some.inj (sourceP768L18964S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0032.rowP768L18964S3O0 p w inside
  · subst k
    have same : P768L18964S4O0.box = b := Option.some.inj (sourceP768L18964S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0032.rowP768L18964S4O0 p w inside
  · subst k
    have same : P768L19076S0O0.box = b := Option.some.inj (sourceP768L19076S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0032.rowP768L19076S0O0 p w inside
  · subst k
    have same : P768L19076S1O0.box = b := Option.some.inj (sourceP768L19076S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0032.rowP768L19076S1O0 p w inside
  · subst k
    have same : P768L19076S2O0.box = b := Option.some.inj (sourceP768L19076S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0032.rowP768L19076S2O0 p w inside
  · subst k
    have same : P768L19076S7O0.box = b := Option.some.inj (sourceP768L19076S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0032.rowP768L19076S7O0 p w inside
  · subst k
    have same : P768L19076S8O0.box = b := Option.some.inj (sourceP768L19076S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0032.rowP768L19076S8O0 p w inside
  · subst k
    have same : P768L19076S9O0.box = b := Option.some.inj (sourceP768L19076S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0032.rowP768L19076S9O0 p w inside
  · subst k
    have same : P768L19076S10O0.box = b := Option.some.inj (sourceP768L19076S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0032.rowP768L19076S10O0 p w inside
  · subst k
    have same : P768L19076S13O0.box = b := Option.some.inj (sourceP768L19076S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0032.rowP768L19076S13O0 p w inside
  · subst k
    have same : P768L19076S14O0.box = b := Option.some.inj (sourceP768L19076S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0032.rowP768L19076S14O0 p w inside
  · subst k
    have same : P768L19076S15O0.box = b := Option.some.inj (sourceP768L19076S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0032.rowP768L19076S15O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0032
