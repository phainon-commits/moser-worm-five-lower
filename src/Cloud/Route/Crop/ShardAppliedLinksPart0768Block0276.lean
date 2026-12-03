import Cloud.Route.Crop.AppliedLinksPart0768Block0276
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0276
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,34899,2,0),P768L34899S2O0.box),((768,34899,3,0),P768L34899S3O0.box),((768,34899,4,0),P768L34899S4O0.box),((768,34945,15,0),P768L34945S15O0.box),((768,34982,1,0),P768L34982S1O0.box),((768,34982,2,0),P768L34982S2O0.box),((768,34982,7,0),P768L34982S7O0.box),((768,34982,8,0),P768L34982S8O0.box),((768,35058,2,0),P768L35058S2O0.box),((768,35058,3,0),P768L35058S3O0.box),((768,35069,1,0),P768L35069S1O0.box),((768,35078,10,0),P768L35078S10O0.box),((768,35078,12,0),P768L35078S12O0.box),((768,35078,14,0),P768L35078S14O0.box),((768,35078,16,0),P768L35078S16O0.box),((768,35079,4,0),P768L35079S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L34899S2O0 : source (768,34899,2,0) = some P768L34899S2O0.box := by decide +kernel
theorem sourceP768L34899S3O0 : source (768,34899,3,0) = some P768L34899S3O0.box := by decide +kernel
theorem sourceP768L34899S4O0 : source (768,34899,4,0) = some P768L34899S4O0.box := by decide +kernel
theorem sourceP768L34945S15O0 : source (768,34945,15,0) = some P768L34945S15O0.box := by decide +kernel
theorem sourceP768L34982S1O0 : source (768,34982,1,0) = some P768L34982S1O0.box := by decide +kernel
theorem sourceP768L34982S2O0 : source (768,34982,2,0) = some P768L34982S2O0.box := by decide +kernel
theorem sourceP768L34982S7O0 : source (768,34982,7,0) = some P768L34982S7O0.box := by decide +kernel
theorem sourceP768L34982S8O0 : source (768,34982,8,0) = some P768L34982S8O0.box := by decide +kernel
theorem sourceP768L35058S2O0 : source (768,35058,2,0) = some P768L35058S2O0.box := by decide +kernel
theorem sourceP768L35058S3O0 : source (768,35058,3,0) = some P768L35058S3O0.box := by decide +kernel
theorem sourceP768L35069S1O0 : source (768,35069,1,0) = some P768L35069S1O0.box := by decide +kernel
theorem sourceP768L35078S10O0 : source (768,35078,10,0) = some P768L35078S10O0.box := by decide +kernel
theorem sourceP768L35078S12O0 : source (768,35078,12,0) = some P768L35078S12O0.box := by decide +kernel
theorem sourceP768L35078S14O0 : source (768,35078,14,0) = some P768L35078S14O0.box := by decide +kernel
theorem sourceP768L35078S16O0 : source (768,35078,16,0) = some P768L35078S16O0.box := by decide +kernel
theorem sourceP768L35079S4O0 : source (768,35079,4,0) = some P768L35079S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,34899,2,0) ∨ k = (768,34899,3,0) ∨ k = (768,34899,4,0) ∨ k = (768,34945,15,0) ∨ k = (768,34982,1,0) ∨ k = (768,34982,2,0) ∨ k = (768,34982,7,0) ∨ k = (768,34982,8,0) ∨ k = (768,35058,2,0) ∨ k = (768,35058,3,0) ∨ k = (768,35069,1,0) ∨ k = (768,35078,10,0) ∨ k = (768,35078,12,0) ∨ k = (768,35078,14,0) ∨ k = (768,35078,16,0) ∨ k = (768,35079,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L34899S2O0.box = b := Option.some.inj (sourceP768L34899S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0276.rowP768L34899S2O0 p w inside
  · subst k
    have same : P768L34899S3O0.box = b := Option.some.inj (sourceP768L34899S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0276.rowP768L34899S3O0 p w inside
  · subst k
    have same : P768L34899S4O0.box = b := Option.some.inj (sourceP768L34899S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0276.rowP768L34899S4O0 p w inside
  · subst k
    have same : P768L34945S15O0.box = b := Option.some.inj (sourceP768L34945S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0276.rowP768L34945S15O0 p w inside
  · subst k
    have same : P768L34982S1O0.box = b := Option.some.inj (sourceP768L34982S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0276.rowP768L34982S1O0 p w inside
  · subst k
    have same : P768L34982S2O0.box = b := Option.some.inj (sourceP768L34982S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0276.rowP768L34982S2O0 p w inside
  · subst k
    have same : P768L34982S7O0.box = b := Option.some.inj (sourceP768L34982S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0276.rowP768L34982S7O0 p w inside
  · subst k
    have same : P768L34982S8O0.box = b := Option.some.inj (sourceP768L34982S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0276.rowP768L34982S8O0 p w inside
  · subst k
    have same : P768L35058S2O0.box = b := Option.some.inj (sourceP768L35058S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0276.rowP768L35058S2O0 p w inside
  · subst k
    have same : P768L35058S3O0.box = b := Option.some.inj (sourceP768L35058S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0276.rowP768L35058S3O0 p w inside
  · subst k
    have same : P768L35069S1O0.box = b := Option.some.inj (sourceP768L35069S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0276.rowP768L35069S1O0 p w inside
  · subst k
    have same : P768L35078S10O0.box = b := Option.some.inj (sourceP768L35078S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0276.rowP768L35078S10O0 p w inside
  · subst k
    have same : P768L35078S12O0.box = b := Option.some.inj (sourceP768L35078S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0276.rowP768L35078S12O0 p w inside
  · subst k
    have same : P768L35078S14O0.box = b := Option.some.inj (sourceP768L35078S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0276.rowP768L35078S14O0 p w inside
  · subst k
    have same : P768L35078S16O0.box = b := Option.some.inj (sourceP768L35078S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0276.rowP768L35078S16O0 p w inside
  · subst k
    have same : P768L35079S4O0.box = b := Option.some.inj (sourceP768L35079S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0276.rowP768L35079S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0276
