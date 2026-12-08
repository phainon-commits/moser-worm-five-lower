import Cloud.Route.Crop.AppliedLinksPart0768Block0075
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0075
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,26811,1,0),P768L26811S1O0.box),((768,26811,2,0),P768L26811S2O0.box),((768,26817,1,0),P768L26817S1O0.box),((768,26821,0,0),P768L26821S0O0.box),((768,26821,1,0),P768L26821S1O0.box),((768,26821,2,0),P768L26821S2O0.box),((768,26821,3,0),P768L26821S3O0.box),((768,26825,1,0),P768L26825S1O0.box),((768,26825,3,0),P768L26825S3O0.box),((768,26826,1,0),P768L26826S1O0.box),((768,26869,1,0),P768L26869S1O0.box),((768,26869,3,0),P768L26869S3O0.box),((768,26883,1,0),P768L26883S1O0.box),((768,26883,7,0),P768L26883S7O0.box),((768,26892,0,0),P768L26892S0O0.box),((768,26892,6,0),P768L26892S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L26811S1O0 : source (768,26811,1,0) = some P768L26811S1O0.box := by decide +kernel
theorem sourceP768L26811S2O0 : source (768,26811,2,0) = some P768L26811S2O0.box := by decide +kernel
theorem sourceP768L26817S1O0 : source (768,26817,1,0) = some P768L26817S1O0.box := by decide +kernel
theorem sourceP768L26821S0O0 : source (768,26821,0,0) = some P768L26821S0O0.box := by decide +kernel
theorem sourceP768L26821S1O0 : source (768,26821,1,0) = some P768L26821S1O0.box := by decide +kernel
theorem sourceP768L26821S2O0 : source (768,26821,2,0) = some P768L26821S2O0.box := by decide +kernel
theorem sourceP768L26821S3O0 : source (768,26821,3,0) = some P768L26821S3O0.box := by decide +kernel
theorem sourceP768L26825S1O0 : source (768,26825,1,0) = some P768L26825S1O0.box := by decide +kernel
theorem sourceP768L26825S3O0 : source (768,26825,3,0) = some P768L26825S3O0.box := by decide +kernel
theorem sourceP768L26826S1O0 : source (768,26826,1,0) = some P768L26826S1O0.box := by decide +kernel
theorem sourceP768L26869S1O0 : source (768,26869,1,0) = some P768L26869S1O0.box := by decide +kernel
theorem sourceP768L26869S3O0 : source (768,26869,3,0) = some P768L26869S3O0.box := by decide +kernel
theorem sourceP768L26883S1O0 : source (768,26883,1,0) = some P768L26883S1O0.box := by decide +kernel
theorem sourceP768L26883S7O0 : source (768,26883,7,0) = some P768L26883S7O0.box := by decide +kernel
theorem sourceP768L26892S0O0 : source (768,26892,0,0) = some P768L26892S0O0.box := by decide +kernel
theorem sourceP768L26892S6O0 : source (768,26892,6,0) = some P768L26892S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,26811,1,0) ∨ k = (768,26811,2,0) ∨ k = (768,26817,1,0) ∨ k = (768,26821,0,0) ∨ k = (768,26821,1,0) ∨ k = (768,26821,2,0) ∨ k = (768,26821,3,0) ∨ k = (768,26825,1,0) ∨ k = (768,26825,3,0) ∨ k = (768,26826,1,0) ∨ k = (768,26869,1,0) ∨ k = (768,26869,3,0) ∨ k = (768,26883,1,0) ∨ k = (768,26883,7,0) ∨ k = (768,26892,0,0) ∨ k = (768,26892,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L26811S1O0.box = b := Option.some.inj (sourceP768L26811S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0075.rowP768L26811S1O0 p w inside
  · subst k
    have same : P768L26811S2O0.box = b := Option.some.inj (sourceP768L26811S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0075.rowP768L26811S2O0 p w inside
  · subst k
    have same : P768L26817S1O0.box = b := Option.some.inj (sourceP768L26817S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0075.rowP768L26817S1O0 p w inside
  · subst k
    have same : P768L26821S0O0.box = b := Option.some.inj (sourceP768L26821S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0075.rowP768L26821S0O0 p w inside
  · subst k
    have same : P768L26821S1O0.box = b := Option.some.inj (sourceP768L26821S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0075.rowP768L26821S1O0 p w inside
  · subst k
    have same : P768L26821S2O0.box = b := Option.some.inj (sourceP768L26821S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0075.rowP768L26821S2O0 p w inside
  · subst k
    have same : P768L26821S3O0.box = b := Option.some.inj (sourceP768L26821S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0075.rowP768L26821S3O0 p w inside
  · subst k
    have same : P768L26825S1O0.box = b := Option.some.inj (sourceP768L26825S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0075.rowP768L26825S1O0 p w inside
  · subst k
    have same : P768L26825S3O0.box = b := Option.some.inj (sourceP768L26825S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0075.rowP768L26825S3O0 p w inside
  · subst k
    have same : P768L26826S1O0.box = b := Option.some.inj (sourceP768L26826S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0075.rowP768L26826S1O0 p w inside
  · subst k
    have same : P768L26869S1O0.box = b := Option.some.inj (sourceP768L26869S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0075.rowP768L26869S1O0 p w inside
  · subst k
    have same : P768L26869S3O0.box = b := Option.some.inj (sourceP768L26869S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0075.rowP768L26869S3O0 p w inside
  · subst k
    have same : P768L26883S1O0.box = b := Option.some.inj (sourceP768L26883S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0075.rowP768L26883S1O0 p w inside
  · subst k
    have same : P768L26883S7O0.box = b := Option.some.inj (sourceP768L26883S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0075.rowP768L26883S7O0 p w inside
  · subst k
    have same : P768L26892S0O0.box = b := Option.some.inj (sourceP768L26892S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0075.rowP768L26892S0O0 p w inside
  · subst k
    have same : P768L26892S6O0.box = b := Option.some.inj (sourceP768L26892S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0075.rowP768L26892S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0075
