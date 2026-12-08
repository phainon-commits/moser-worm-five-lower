import Cloud.Route.Crop.AppliedLinksPart0768Block0018
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0018
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,14826,33,0),P768L14826S33O0.box),((768,14826,34,0),P768L14826S34O0.box),((768,14826,37,0),P768L14826S37O0.box),((768,14826,38,0),P768L14826S38O0.box),((768,14833,0,0),P768L14833S0O0.box),((768,14833,1,0),P768L14833S1O0.box),((768,14833,2,0),P768L14833S2O0.box),((768,14833,3,0),P768L14833S3O0.box),((768,14833,4,0),P768L14833S4O0.box),((768,14833,5,0),P768L14833S5O0.box),((768,14835,0,0),P768L14835S0O0.box),((768,14835,2,0),P768L14835S2O0.box),((768,14838,0,0),P768L14838S0O0.box),((768,14838,1,0),P768L14838S1O0.box),((768,14838,2,0),P768L14838S2O0.box),((768,14838,3,0),P768L14838S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L14826S33O0 : source (768,14826,33,0) = some P768L14826S33O0.box := by decide +kernel
theorem sourceP768L14826S34O0 : source (768,14826,34,0) = some P768L14826S34O0.box := by decide +kernel
theorem sourceP768L14826S37O0 : source (768,14826,37,0) = some P768L14826S37O0.box := by decide +kernel
theorem sourceP768L14826S38O0 : source (768,14826,38,0) = some P768L14826S38O0.box := by decide +kernel
theorem sourceP768L14833S0O0 : source (768,14833,0,0) = some P768L14833S0O0.box := by decide +kernel
theorem sourceP768L14833S1O0 : source (768,14833,1,0) = some P768L14833S1O0.box := by decide +kernel
theorem sourceP768L14833S2O0 : source (768,14833,2,0) = some P768L14833S2O0.box := by decide +kernel
theorem sourceP768L14833S3O0 : source (768,14833,3,0) = some P768L14833S3O0.box := by decide +kernel
theorem sourceP768L14833S4O0 : source (768,14833,4,0) = some P768L14833S4O0.box := by decide +kernel
theorem sourceP768L14833S5O0 : source (768,14833,5,0) = some P768L14833S5O0.box := by decide +kernel
theorem sourceP768L14835S0O0 : source (768,14835,0,0) = some P768L14835S0O0.box := by decide +kernel
theorem sourceP768L14835S2O0 : source (768,14835,2,0) = some P768L14835S2O0.box := by decide +kernel
theorem sourceP768L14838S0O0 : source (768,14838,0,0) = some P768L14838S0O0.box := by decide +kernel
theorem sourceP768L14838S1O0 : source (768,14838,1,0) = some P768L14838S1O0.box := by decide +kernel
theorem sourceP768L14838S2O0 : source (768,14838,2,0) = some P768L14838S2O0.box := by decide +kernel
theorem sourceP768L14838S3O0 : source (768,14838,3,0) = some P768L14838S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,14826,33,0) ∨ k = (768,14826,34,0) ∨ k = (768,14826,37,0) ∨ k = (768,14826,38,0) ∨ k = (768,14833,0,0) ∨ k = (768,14833,1,0) ∨ k = (768,14833,2,0) ∨ k = (768,14833,3,0) ∨ k = (768,14833,4,0) ∨ k = (768,14833,5,0) ∨ k = (768,14835,0,0) ∨ k = (768,14835,2,0) ∨ k = (768,14838,0,0) ∨ k = (768,14838,1,0) ∨ k = (768,14838,2,0) ∨ k = (768,14838,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L14826S33O0.box = b := Option.some.inj (sourceP768L14826S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0018.rowP768L14826S33O0 p w inside
  · subst k
    have same : P768L14826S34O0.box = b := Option.some.inj (sourceP768L14826S34O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0018.rowP768L14826S34O0 p w inside
  · subst k
    have same : P768L14826S37O0.box = b := Option.some.inj (sourceP768L14826S37O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0018.rowP768L14826S37O0 p w inside
  · subst k
    have same : P768L14826S38O0.box = b := Option.some.inj (sourceP768L14826S38O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0018.rowP768L14826S38O0 p w inside
  · subst k
    have same : P768L14833S0O0.box = b := Option.some.inj (sourceP768L14833S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0018.rowP768L14833S0O0 p w inside
  · subst k
    have same : P768L14833S1O0.box = b := Option.some.inj (sourceP768L14833S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0018.rowP768L14833S1O0 p w inside
  · subst k
    have same : P768L14833S2O0.box = b := Option.some.inj (sourceP768L14833S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0018.rowP768L14833S2O0 p w inside
  · subst k
    have same : P768L14833S3O0.box = b := Option.some.inj (sourceP768L14833S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0018.rowP768L14833S3O0 p w inside
  · subst k
    have same : P768L14833S4O0.box = b := Option.some.inj (sourceP768L14833S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0018.rowP768L14833S4O0 p w inside
  · subst k
    have same : P768L14833S5O0.box = b := Option.some.inj (sourceP768L14833S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0018.rowP768L14833S5O0 p w inside
  · subst k
    have same : P768L14835S0O0.box = b := Option.some.inj (sourceP768L14835S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0018.rowP768L14835S0O0 p w inside
  · subst k
    have same : P768L14835S2O0.box = b := Option.some.inj (sourceP768L14835S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0018.rowP768L14835S2O0 p w inside
  · subst k
    have same : P768L14838S0O0.box = b := Option.some.inj (sourceP768L14838S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0018.rowP768L14838S0O0 p w inside
  · subst k
    have same : P768L14838S1O0.box = b := Option.some.inj (sourceP768L14838S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0018.rowP768L14838S1O0 p w inside
  · subst k
    have same : P768L14838S2O0.box = b := Option.some.inj (sourceP768L14838S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0018.rowP768L14838S2O0 p w inside
  · subst k
    have same : P768L14838S3O0.box = b := Option.some.inj (sourceP768L14838S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0018.rowP768L14838S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0018
