import Cloud.Route.Crop.AppliedLinksPart0768Block0026
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0026
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,15222,1,0),P768L15222S1O0.box),((768,15222,3,0),P768L15222S3O0.box),((768,15240,0,0),P768L15240S0O0.box),((768,15240,1,0),P768L15240S1O0.box),((768,15240,4,0),P768L15240S4O0.box),((768,15240,6,0),P768L15240S6O0.box),((768,15240,9,0),P768L15240S9O0.box),((768,15240,15,0),P768L15240S15O0.box),((768,15265,0,0),P768L15265S0O0.box),((768,15265,1,0),P768L15265S1O0.box),((768,15265,3,0),P768L15265S3O0.box),((768,15279,0,0),P768L15279S0O0.box),((768,15279,1,0),P768L15279S1O0.box),((768,15279,2,0),P768L15279S2O0.box),((768,15279,3,0),P768L15279S3O0.box),((768,15279,4,0),P768L15279S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L15222S1O0 : source (768,15222,1,0) = some P768L15222S1O0.box := by decide +kernel
theorem sourceP768L15222S3O0 : source (768,15222,3,0) = some P768L15222S3O0.box := by decide +kernel
theorem sourceP768L15240S0O0 : source (768,15240,0,0) = some P768L15240S0O0.box := by decide +kernel
theorem sourceP768L15240S1O0 : source (768,15240,1,0) = some P768L15240S1O0.box := by decide +kernel
theorem sourceP768L15240S4O0 : source (768,15240,4,0) = some P768L15240S4O0.box := by decide +kernel
theorem sourceP768L15240S6O0 : source (768,15240,6,0) = some P768L15240S6O0.box := by decide +kernel
theorem sourceP768L15240S9O0 : source (768,15240,9,0) = some P768L15240S9O0.box := by decide +kernel
theorem sourceP768L15240S15O0 : source (768,15240,15,0) = some P768L15240S15O0.box := by decide +kernel
theorem sourceP768L15265S0O0 : source (768,15265,0,0) = some P768L15265S0O0.box := by decide +kernel
theorem sourceP768L15265S1O0 : source (768,15265,1,0) = some P768L15265S1O0.box := by decide +kernel
theorem sourceP768L15265S3O0 : source (768,15265,3,0) = some P768L15265S3O0.box := by decide +kernel
theorem sourceP768L15279S0O0 : source (768,15279,0,0) = some P768L15279S0O0.box := by decide +kernel
theorem sourceP768L15279S1O0 : source (768,15279,1,0) = some P768L15279S1O0.box := by decide +kernel
theorem sourceP768L15279S2O0 : source (768,15279,2,0) = some P768L15279S2O0.box := by decide +kernel
theorem sourceP768L15279S3O0 : source (768,15279,3,0) = some P768L15279S3O0.box := by decide +kernel
theorem sourceP768L15279S4O0 : source (768,15279,4,0) = some P768L15279S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,15222,1,0) ∨ k = (768,15222,3,0) ∨ k = (768,15240,0,0) ∨ k = (768,15240,1,0) ∨ k = (768,15240,4,0) ∨ k = (768,15240,6,0) ∨ k = (768,15240,9,0) ∨ k = (768,15240,15,0) ∨ k = (768,15265,0,0) ∨ k = (768,15265,1,0) ∨ k = (768,15265,3,0) ∨ k = (768,15279,0,0) ∨ k = (768,15279,1,0) ∨ k = (768,15279,2,0) ∨ k = (768,15279,3,0) ∨ k = (768,15279,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L15222S1O0.box = b := Option.some.inj (sourceP768L15222S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0026.rowP768L15222S1O0 p w inside
  · subst k
    have same : P768L15222S3O0.box = b := Option.some.inj (sourceP768L15222S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0026.rowP768L15222S3O0 p w inside
  · subst k
    have same : P768L15240S0O0.box = b := Option.some.inj (sourceP768L15240S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0026.rowP768L15240S0O0 p w inside
  · subst k
    have same : P768L15240S1O0.box = b := Option.some.inj (sourceP768L15240S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0026.rowP768L15240S1O0 p w inside
  · subst k
    have same : P768L15240S4O0.box = b := Option.some.inj (sourceP768L15240S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0026.rowP768L15240S4O0 p w inside
  · subst k
    have same : P768L15240S6O0.box = b := Option.some.inj (sourceP768L15240S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0026.rowP768L15240S6O0 p w inside
  · subst k
    have same : P768L15240S9O0.box = b := Option.some.inj (sourceP768L15240S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0026.rowP768L15240S9O0 p w inside
  · subst k
    have same : P768L15240S15O0.box = b := Option.some.inj (sourceP768L15240S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0026.rowP768L15240S15O0 p w inside
  · subst k
    have same : P768L15265S0O0.box = b := Option.some.inj (sourceP768L15265S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0026.rowP768L15265S0O0 p w inside
  · subst k
    have same : P768L15265S1O0.box = b := Option.some.inj (sourceP768L15265S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0026.rowP768L15265S1O0 p w inside
  · subst k
    have same : P768L15265S3O0.box = b := Option.some.inj (sourceP768L15265S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0026.rowP768L15265S3O0 p w inside
  · subst k
    have same : P768L15279S0O0.box = b := Option.some.inj (sourceP768L15279S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0026.rowP768L15279S0O0 p w inside
  · subst k
    have same : P768L15279S1O0.box = b := Option.some.inj (sourceP768L15279S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0026.rowP768L15279S1O0 p w inside
  · subst k
    have same : P768L15279S2O0.box = b := Option.some.inj (sourceP768L15279S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0026.rowP768L15279S2O0 p w inside
  · subst k
    have same : P768L15279S3O0.box = b := Option.some.inj (sourceP768L15279S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0026.rowP768L15279S3O0 p w inside
  · subst k
    have same : P768L15279S4O0.box = b := Option.some.inj (sourceP768L15279S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0026.rowP768L15279S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0026
