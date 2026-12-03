import Cloud.Route.Crop.AppliedLinksPart0768Block0022
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0022
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,14962,2,0),P768L14962S2O0.box),((768,15018,0,0),P768L15018S0O0.box),((768,15018,1,0),P768L15018S1O0.box),((768,15018,2,0),P768L15018S2O0.box),((768,15018,3,0),P768L15018S3O0.box),((768,15025,0,0),P768L15025S0O0.box),((768,15025,1,0),P768L15025S1O0.box),((768,15025,2,0),P768L15025S2O0.box),((768,15025,3,0),P768L15025S3O0.box),((768,15037,0,0),P768L15037S0O0.box),((768,15037,1,0),P768L15037S1O0.box),((768,15037,2,0),P768L15037S2O0.box),((768,15037,3,0),P768L15037S3O0.box),((768,15037,7,0),P768L15037S7O0.box),((768,15048,2,0),P768L15048S2O0.box),((768,15048,3,0),P768L15048S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L14962S2O0 : source (768,14962,2,0) = some P768L14962S2O0.box := by decide +kernel
theorem sourceP768L15018S0O0 : source (768,15018,0,0) = some P768L15018S0O0.box := by decide +kernel
theorem sourceP768L15018S1O0 : source (768,15018,1,0) = some P768L15018S1O0.box := by decide +kernel
theorem sourceP768L15018S2O0 : source (768,15018,2,0) = some P768L15018S2O0.box := by decide +kernel
theorem sourceP768L15018S3O0 : source (768,15018,3,0) = some P768L15018S3O0.box := by decide +kernel
theorem sourceP768L15025S0O0 : source (768,15025,0,0) = some P768L15025S0O0.box := by decide +kernel
theorem sourceP768L15025S1O0 : source (768,15025,1,0) = some P768L15025S1O0.box := by decide +kernel
theorem sourceP768L15025S2O0 : source (768,15025,2,0) = some P768L15025S2O0.box := by decide +kernel
theorem sourceP768L15025S3O0 : source (768,15025,3,0) = some P768L15025S3O0.box := by decide +kernel
theorem sourceP768L15037S0O0 : source (768,15037,0,0) = some P768L15037S0O0.box := by decide +kernel
theorem sourceP768L15037S1O0 : source (768,15037,1,0) = some P768L15037S1O0.box := by decide +kernel
theorem sourceP768L15037S2O0 : source (768,15037,2,0) = some P768L15037S2O0.box := by decide +kernel
theorem sourceP768L15037S3O0 : source (768,15037,3,0) = some P768L15037S3O0.box := by decide +kernel
theorem sourceP768L15037S7O0 : source (768,15037,7,0) = some P768L15037S7O0.box := by decide +kernel
theorem sourceP768L15048S2O0 : source (768,15048,2,0) = some P768L15048S2O0.box := by decide +kernel
theorem sourceP768L15048S3O0 : source (768,15048,3,0) = some P768L15048S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,14962,2,0) ∨ k = (768,15018,0,0) ∨ k = (768,15018,1,0) ∨ k = (768,15018,2,0) ∨ k = (768,15018,3,0) ∨ k = (768,15025,0,0) ∨ k = (768,15025,1,0) ∨ k = (768,15025,2,0) ∨ k = (768,15025,3,0) ∨ k = (768,15037,0,0) ∨ k = (768,15037,1,0) ∨ k = (768,15037,2,0) ∨ k = (768,15037,3,0) ∨ k = (768,15037,7,0) ∨ k = (768,15048,2,0) ∨ k = (768,15048,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L14962S2O0.box = b := Option.some.inj (sourceP768L14962S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0022.rowP768L14962S2O0 p w inside
  · subst k
    have same : P768L15018S0O0.box = b := Option.some.inj (sourceP768L15018S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0022.rowP768L15018S0O0 p w inside
  · subst k
    have same : P768L15018S1O0.box = b := Option.some.inj (sourceP768L15018S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0022.rowP768L15018S1O0 p w inside
  · subst k
    have same : P768L15018S2O0.box = b := Option.some.inj (sourceP768L15018S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0022.rowP768L15018S2O0 p w inside
  · subst k
    have same : P768L15018S3O0.box = b := Option.some.inj (sourceP768L15018S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0022.rowP768L15018S3O0 p w inside
  · subst k
    have same : P768L15025S0O0.box = b := Option.some.inj (sourceP768L15025S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0022.rowP768L15025S0O0 p w inside
  · subst k
    have same : P768L15025S1O0.box = b := Option.some.inj (sourceP768L15025S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0022.rowP768L15025S1O0 p w inside
  · subst k
    have same : P768L15025S2O0.box = b := Option.some.inj (sourceP768L15025S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0022.rowP768L15025S2O0 p w inside
  · subst k
    have same : P768L15025S3O0.box = b := Option.some.inj (sourceP768L15025S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0022.rowP768L15025S3O0 p w inside
  · subst k
    have same : P768L15037S0O0.box = b := Option.some.inj (sourceP768L15037S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0022.rowP768L15037S0O0 p w inside
  · subst k
    have same : P768L15037S1O0.box = b := Option.some.inj (sourceP768L15037S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0022.rowP768L15037S1O0 p w inside
  · subst k
    have same : P768L15037S2O0.box = b := Option.some.inj (sourceP768L15037S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0022.rowP768L15037S2O0 p w inside
  · subst k
    have same : P768L15037S3O0.box = b := Option.some.inj (sourceP768L15037S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0022.rowP768L15037S3O0 p w inside
  · subst k
    have same : P768L15037S7O0.box = b := Option.some.inj (sourceP768L15037S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0022.rowP768L15037S7O0 p w inside
  · subst k
    have same : P768L15048S2O0.box = b := Option.some.inj (sourceP768L15048S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0022.rowP768L15048S2O0 p w inside
  · subst k
    have same : P768L15048S3O0.box = b := Option.some.inj (sourceP768L15048S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0022.rowP768L15048S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0022
