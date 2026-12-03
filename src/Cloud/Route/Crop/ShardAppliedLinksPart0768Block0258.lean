import Cloud.Route.Crop.AppliedLinksPart0768Block0258
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0258
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,34682,2,0),P768L34682S2O0.box),((768,34691,1,0),P768L34691S1O0.box),((768,34703,2,0),P768L34703S2O0.box),((768,34703,3,0),P768L34703S3O0.box),((768,34703,6,0),P768L34703S6O0.box),((768,34703,7,0),P768L34703S7O0.box),((768,34703,15,0),P768L34703S15O0.box),((768,34703,16,0),P768L34703S16O0.box),((768,34703,17,0),P768L34703S17O0.box),((768,34703,18,0),P768L34703S18O0.box),((768,34705,1,0),P768L34705S1O0.box),((768,34705,2,0),P768L34705S2O0.box),((768,34705,9,0),P768L34705S9O0.box),((768,34705,10,0),P768L34705S10O0.box),((768,34709,2,0),P768L34709S2O0.box),((768,34709,11,0),P768L34709S11O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L34682S2O0 : source (768,34682,2,0) = some P768L34682S2O0.box := by decide +kernel
theorem sourceP768L34691S1O0 : source (768,34691,1,0) = some P768L34691S1O0.box := by decide +kernel
theorem sourceP768L34703S2O0 : source (768,34703,2,0) = some P768L34703S2O0.box := by decide +kernel
theorem sourceP768L34703S3O0 : source (768,34703,3,0) = some P768L34703S3O0.box := by decide +kernel
theorem sourceP768L34703S6O0 : source (768,34703,6,0) = some P768L34703S6O0.box := by decide +kernel
theorem sourceP768L34703S7O0 : source (768,34703,7,0) = some P768L34703S7O0.box := by decide +kernel
theorem sourceP768L34703S15O0 : source (768,34703,15,0) = some P768L34703S15O0.box := by decide +kernel
theorem sourceP768L34703S16O0 : source (768,34703,16,0) = some P768L34703S16O0.box := by decide +kernel
theorem sourceP768L34703S17O0 : source (768,34703,17,0) = some P768L34703S17O0.box := by decide +kernel
theorem sourceP768L34703S18O0 : source (768,34703,18,0) = some P768L34703S18O0.box := by decide +kernel
theorem sourceP768L34705S1O0 : source (768,34705,1,0) = some P768L34705S1O0.box := by decide +kernel
theorem sourceP768L34705S2O0 : source (768,34705,2,0) = some P768L34705S2O0.box := by decide +kernel
theorem sourceP768L34705S9O0 : source (768,34705,9,0) = some P768L34705S9O0.box := by decide +kernel
theorem sourceP768L34705S10O0 : source (768,34705,10,0) = some P768L34705S10O0.box := by decide +kernel
theorem sourceP768L34709S2O0 : source (768,34709,2,0) = some P768L34709S2O0.box := by decide +kernel
theorem sourceP768L34709S11O0 : source (768,34709,11,0) = some P768L34709S11O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,34682,2,0) ∨ k = (768,34691,1,0) ∨ k = (768,34703,2,0) ∨ k = (768,34703,3,0) ∨ k = (768,34703,6,0) ∨ k = (768,34703,7,0) ∨ k = (768,34703,15,0) ∨ k = (768,34703,16,0) ∨ k = (768,34703,17,0) ∨ k = (768,34703,18,0) ∨ k = (768,34705,1,0) ∨ k = (768,34705,2,0) ∨ k = (768,34705,9,0) ∨ k = (768,34705,10,0) ∨ k = (768,34709,2,0) ∨ k = (768,34709,11,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L34682S2O0.box = b := Option.some.inj (sourceP768L34682S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0258.rowP768L34682S2O0 p w inside
  · subst k
    have same : P768L34691S1O0.box = b := Option.some.inj (sourceP768L34691S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0258.rowP768L34691S1O0 p w inside
  · subst k
    have same : P768L34703S2O0.box = b := Option.some.inj (sourceP768L34703S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0258.rowP768L34703S2O0 p w inside
  · subst k
    have same : P768L34703S3O0.box = b := Option.some.inj (sourceP768L34703S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0258.rowP768L34703S3O0 p w inside
  · subst k
    have same : P768L34703S6O0.box = b := Option.some.inj (sourceP768L34703S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0258.rowP768L34703S6O0 p w inside
  · subst k
    have same : P768L34703S7O0.box = b := Option.some.inj (sourceP768L34703S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0258.rowP768L34703S7O0 p w inside
  · subst k
    have same : P768L34703S15O0.box = b := Option.some.inj (sourceP768L34703S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0258.rowP768L34703S15O0 p w inside
  · subst k
    have same : P768L34703S16O0.box = b := Option.some.inj (sourceP768L34703S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0258.rowP768L34703S16O0 p w inside
  · subst k
    have same : P768L34703S17O0.box = b := Option.some.inj (sourceP768L34703S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0258.rowP768L34703S17O0 p w inside
  · subst k
    have same : P768L34703S18O0.box = b := Option.some.inj (sourceP768L34703S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0258.rowP768L34703S18O0 p w inside
  · subst k
    have same : P768L34705S1O0.box = b := Option.some.inj (sourceP768L34705S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0258.rowP768L34705S1O0 p w inside
  · subst k
    have same : P768L34705S2O0.box = b := Option.some.inj (sourceP768L34705S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0258.rowP768L34705S2O0 p w inside
  · subst k
    have same : P768L34705S9O0.box = b := Option.some.inj (sourceP768L34705S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0258.rowP768L34705S9O0 p w inside
  · subst k
    have same : P768L34705S10O0.box = b := Option.some.inj (sourceP768L34705S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0258.rowP768L34705S10O0 p w inside
  · subst k
    have same : P768L34709S2O0.box = b := Option.some.inj (sourceP768L34709S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0258.rowP768L34709S2O0 p w inside
  · subst k
    have same : P768L34709S11O0.box = b := Option.some.inj (sourceP768L34709S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0258.rowP768L34709S11O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0258
