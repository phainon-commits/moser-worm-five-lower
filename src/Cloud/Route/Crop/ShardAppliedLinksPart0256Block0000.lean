import Cloud.Route.Crop.AppliedLinksPart0256Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,14,0,0),P256L14S0O0.box),((256,14,1,0),P256L14S1O0.box),((256,14,2,0),P256L14S2O0.box),((256,14,3,0),P256L14S3O0.box),((256,14,4,0),P256L14S4O0.box),((256,14,5,0),P256L14S5O0.box),((256,14,6,0),P256L14S6O0.box),((256,14,7,0),P256L14S7O0.box),((256,14,8,0),P256L14S8O0.box),((256,14,9,0),P256L14S9O0.box),((256,185,1,0),P256L185S1O0.box),((256,345,0,0),P256L345S0O0.box),((256,345,1,0),P256L345S1O0.box),((256,345,2,0),P256L345S2O0.box),((256,345,3,0),P256L345S3O0.box),((256,654,0,0),P256L654S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L14S0O0 : source (256,14,0,0) = some P256L14S0O0.box := by decide +kernel
theorem sourceP256L14S1O0 : source (256,14,1,0) = some P256L14S1O0.box := by decide +kernel
theorem sourceP256L14S2O0 : source (256,14,2,0) = some P256L14S2O0.box := by decide +kernel
theorem sourceP256L14S3O0 : source (256,14,3,0) = some P256L14S3O0.box := by decide +kernel
theorem sourceP256L14S4O0 : source (256,14,4,0) = some P256L14S4O0.box := by decide +kernel
theorem sourceP256L14S5O0 : source (256,14,5,0) = some P256L14S5O0.box := by decide +kernel
theorem sourceP256L14S6O0 : source (256,14,6,0) = some P256L14S6O0.box := by decide +kernel
theorem sourceP256L14S7O0 : source (256,14,7,0) = some P256L14S7O0.box := by decide +kernel
theorem sourceP256L14S8O0 : source (256,14,8,0) = some P256L14S8O0.box := by decide +kernel
theorem sourceP256L14S9O0 : source (256,14,9,0) = some P256L14S9O0.box := by decide +kernel
theorem sourceP256L185S1O0 : source (256,185,1,0) = some P256L185S1O0.box := by decide +kernel
theorem sourceP256L345S0O0 : source (256,345,0,0) = some P256L345S0O0.box := by decide +kernel
theorem sourceP256L345S1O0 : source (256,345,1,0) = some P256L345S1O0.box := by decide +kernel
theorem sourceP256L345S2O0 : source (256,345,2,0) = some P256L345S2O0.box := by decide +kernel
theorem sourceP256L345S3O0 : source (256,345,3,0) = some P256L345S3O0.box := by decide +kernel
theorem sourceP256L654S0O0 : source (256,654,0,0) = some P256L654S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,14,0,0) ∨ k = (256,14,1,0) ∨ k = (256,14,2,0) ∨ k = (256,14,3,0) ∨ k = (256,14,4,0) ∨ k = (256,14,5,0) ∨ k = (256,14,6,0) ∨ k = (256,14,7,0) ∨ k = (256,14,8,0) ∨ k = (256,14,9,0) ∨ k = (256,185,1,0) ∨ k = (256,345,0,0) ∨ k = (256,345,1,0) ∨ k = (256,345,2,0) ∨ k = (256,345,3,0) ∨ k = (256,654,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L14S0O0.box = b := Option.some.inj (sourceP256L14S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0000.rowP256L14S0O0 p w inside
  · subst k
    have same : P256L14S1O0.box = b := Option.some.inj (sourceP256L14S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0000.rowP256L14S1O0 p w inside
  · subst k
    have same : P256L14S2O0.box = b := Option.some.inj (sourceP256L14S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0000.rowP256L14S2O0 p w inside
  · subst k
    have same : P256L14S3O0.box = b := Option.some.inj (sourceP256L14S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0000.rowP256L14S3O0 p w inside
  · subst k
    have same : P256L14S4O0.box = b := Option.some.inj (sourceP256L14S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0000.rowP256L14S4O0 p w inside
  · subst k
    have same : P256L14S5O0.box = b := Option.some.inj (sourceP256L14S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0000.rowP256L14S5O0 p w inside
  · subst k
    have same : P256L14S6O0.box = b := Option.some.inj (sourceP256L14S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0000.rowP256L14S6O0 p w inside
  · subst k
    have same : P256L14S7O0.box = b := Option.some.inj (sourceP256L14S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0000.rowP256L14S7O0 p w inside
  · subst k
    have same : P256L14S8O0.box = b := Option.some.inj (sourceP256L14S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0000.rowP256L14S8O0 p w inside
  · subst k
    have same : P256L14S9O0.box = b := Option.some.inj (sourceP256L14S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0000.rowP256L14S9O0 p w inside
  · subst k
    have same : P256L185S1O0.box = b := Option.some.inj (sourceP256L185S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0000.rowP256L185S1O0 p w inside
  · subst k
    have same : P256L345S0O0.box = b := Option.some.inj (sourceP256L345S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0000.rowP256L345S0O0 p w inside
  · subst k
    have same : P256L345S1O0.box = b := Option.some.inj (sourceP256L345S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0000.rowP256L345S1O0 p w inside
  · subst k
    have same : P256L345S2O0.box = b := Option.some.inj (sourceP256L345S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0000.rowP256L345S2O0 p w inside
  · subst k
    have same : P256L345S3O0.box = b := Option.some.inj (sourceP256L345S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0000.rowP256L345S3O0 p w inside
  · subst k
    have same : P256L654S0O0.box = b := Option.some.inj (sourceP256L654S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0000.rowP256L654S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0000
