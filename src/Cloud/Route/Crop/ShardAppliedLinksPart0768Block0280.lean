import Cloud.Route.Crop.AppliedLinksPart0768Block0280
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0280
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,35340,0,0),P768L35340S0O0.box),((768,35340,1,0),P768L35340S1O0.box),((768,35346,1,0),P768L35346S1O0.box),((768,35351,14,0),P768L35351S14O0.box),((768,35354,1,0),P768L35354S1O0.box),((768,35356,1,0),P768L35356S1O0.box),((768,35356,4,0),P768L35356S4O0.box),((768,35356,5,0),P768L35356S5O0.box),((768,35356,6,0),P768L35356S6O0.box),((768,35375,1,0),P768L35375S1O0.box),((768,35375,3,0),P768L35375S3O0.box),((768,35375,4,0),P768L35375S4O0.box),((768,35375,5,0),P768L35375S5O0.box),((768,35375,6,0),P768L35375S6O0.box),((768,35375,7,0),P768L35375S7O0.box),((768,35375,8,0),P768L35375S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L35340S0O0 : source (768,35340,0,0) = some P768L35340S0O0.box := by decide +kernel
theorem sourceP768L35340S1O0 : source (768,35340,1,0) = some P768L35340S1O0.box := by decide +kernel
theorem sourceP768L35346S1O0 : source (768,35346,1,0) = some P768L35346S1O0.box := by decide +kernel
theorem sourceP768L35351S14O0 : source (768,35351,14,0) = some P768L35351S14O0.box := by decide +kernel
theorem sourceP768L35354S1O0 : source (768,35354,1,0) = some P768L35354S1O0.box := by decide +kernel
theorem sourceP768L35356S1O0 : source (768,35356,1,0) = some P768L35356S1O0.box := by decide +kernel
theorem sourceP768L35356S4O0 : source (768,35356,4,0) = some P768L35356S4O0.box := by decide +kernel
theorem sourceP768L35356S5O0 : source (768,35356,5,0) = some P768L35356S5O0.box := by decide +kernel
theorem sourceP768L35356S6O0 : source (768,35356,6,0) = some P768L35356S6O0.box := by decide +kernel
theorem sourceP768L35375S1O0 : source (768,35375,1,0) = some P768L35375S1O0.box := by decide +kernel
theorem sourceP768L35375S3O0 : source (768,35375,3,0) = some P768L35375S3O0.box := by decide +kernel
theorem sourceP768L35375S4O0 : source (768,35375,4,0) = some P768L35375S4O0.box := by decide +kernel
theorem sourceP768L35375S5O0 : source (768,35375,5,0) = some P768L35375S5O0.box := by decide +kernel
theorem sourceP768L35375S6O0 : source (768,35375,6,0) = some P768L35375S6O0.box := by decide +kernel
theorem sourceP768L35375S7O0 : source (768,35375,7,0) = some P768L35375S7O0.box := by decide +kernel
theorem sourceP768L35375S8O0 : source (768,35375,8,0) = some P768L35375S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,35340,0,0) ∨ k = (768,35340,1,0) ∨ k = (768,35346,1,0) ∨ k = (768,35351,14,0) ∨ k = (768,35354,1,0) ∨ k = (768,35356,1,0) ∨ k = (768,35356,4,0) ∨ k = (768,35356,5,0) ∨ k = (768,35356,6,0) ∨ k = (768,35375,1,0) ∨ k = (768,35375,3,0) ∨ k = (768,35375,4,0) ∨ k = (768,35375,5,0) ∨ k = (768,35375,6,0) ∨ k = (768,35375,7,0) ∨ k = (768,35375,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L35340S0O0.box = b := Option.some.inj (sourceP768L35340S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0280.rowP768L35340S0O0 p w inside
  · subst k
    have same : P768L35340S1O0.box = b := Option.some.inj (sourceP768L35340S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0280.rowP768L35340S1O0 p w inside
  · subst k
    have same : P768L35346S1O0.box = b := Option.some.inj (sourceP768L35346S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0280.rowP768L35346S1O0 p w inside
  · subst k
    have same : P768L35351S14O0.box = b := Option.some.inj (sourceP768L35351S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0280.rowP768L35351S14O0 p w inside
  · subst k
    have same : P768L35354S1O0.box = b := Option.some.inj (sourceP768L35354S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0280.rowP768L35354S1O0 p w inside
  · subst k
    have same : P768L35356S1O0.box = b := Option.some.inj (sourceP768L35356S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0280.rowP768L35356S1O0 p w inside
  · subst k
    have same : P768L35356S4O0.box = b := Option.some.inj (sourceP768L35356S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0280.rowP768L35356S4O0 p w inside
  · subst k
    have same : P768L35356S5O0.box = b := Option.some.inj (sourceP768L35356S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0280.rowP768L35356S5O0 p w inside
  · subst k
    have same : P768L35356S6O0.box = b := Option.some.inj (sourceP768L35356S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0280.rowP768L35356S6O0 p w inside
  · subst k
    have same : P768L35375S1O0.box = b := Option.some.inj (sourceP768L35375S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0280.rowP768L35375S1O0 p w inside
  · subst k
    have same : P768L35375S3O0.box = b := Option.some.inj (sourceP768L35375S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0280.rowP768L35375S3O0 p w inside
  · subst k
    have same : P768L35375S4O0.box = b := Option.some.inj (sourceP768L35375S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0280.rowP768L35375S4O0 p w inside
  · subst k
    have same : P768L35375S5O0.box = b := Option.some.inj (sourceP768L35375S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0280.rowP768L35375S5O0 p w inside
  · subst k
    have same : P768L35375S6O0.box = b := Option.some.inj (sourceP768L35375S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0280.rowP768L35375S6O0 p w inside
  · subst k
    have same : P768L35375S7O0.box = b := Option.some.inj (sourceP768L35375S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0280.rowP768L35375S7O0 p w inside
  · subst k
    have same : P768L35375S8O0.box = b := Option.some.inj (sourceP768L35375S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0280.rowP768L35375S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0280
