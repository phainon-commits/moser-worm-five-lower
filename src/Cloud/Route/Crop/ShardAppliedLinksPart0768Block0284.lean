import Cloud.Route.Crop.AppliedLinksPart0768Block0284
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0284
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,35528,13,0),P768L35528S13O0.box),((768,35528,20,0),P768L35528S20O0.box),((768,35528,21,0),P768L35528S21O0.box),((768,35531,1,0),P768L35531S1O0.box),((768,35531,2,0),P768L35531S2O0.box),((768,35531,8,0),P768L35531S8O0.box),((768,35531,13,0),P768L35531S13O0.box),((768,35531,14,0),P768L35531S14O0.box),((768,35531,24,0),P768L35531S24O0.box),((768,35531,25,0),P768L35531S25O0.box),((768,35531,26,0),P768L35531S26O0.box),((768,35534,0,0),P768L35534S0O0.box),((768,35534,3,0),P768L35534S3O0.box),((768,35534,8,0),P768L35534S8O0.box),((768,35536,0,0),P768L35536S0O0.box),((768,35536,3,0),P768L35536S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L35528S13O0 : source (768,35528,13,0) = some P768L35528S13O0.box := by decide +kernel
theorem sourceP768L35528S20O0 : source (768,35528,20,0) = some P768L35528S20O0.box := by decide +kernel
theorem sourceP768L35528S21O0 : source (768,35528,21,0) = some P768L35528S21O0.box := by decide +kernel
theorem sourceP768L35531S1O0 : source (768,35531,1,0) = some P768L35531S1O0.box := by decide +kernel
theorem sourceP768L35531S2O0 : source (768,35531,2,0) = some P768L35531S2O0.box := by decide +kernel
theorem sourceP768L35531S8O0 : source (768,35531,8,0) = some P768L35531S8O0.box := by decide +kernel
theorem sourceP768L35531S13O0 : source (768,35531,13,0) = some P768L35531S13O0.box := by decide +kernel
theorem sourceP768L35531S14O0 : source (768,35531,14,0) = some P768L35531S14O0.box := by decide +kernel
theorem sourceP768L35531S24O0 : source (768,35531,24,0) = some P768L35531S24O0.box := by decide +kernel
theorem sourceP768L35531S25O0 : source (768,35531,25,0) = some P768L35531S25O0.box := by decide +kernel
theorem sourceP768L35531S26O0 : source (768,35531,26,0) = some P768L35531S26O0.box := by decide +kernel
theorem sourceP768L35534S0O0 : source (768,35534,0,0) = some P768L35534S0O0.box := by decide +kernel
theorem sourceP768L35534S3O0 : source (768,35534,3,0) = some P768L35534S3O0.box := by decide +kernel
theorem sourceP768L35534S8O0 : source (768,35534,8,0) = some P768L35534S8O0.box := by decide +kernel
theorem sourceP768L35536S0O0 : source (768,35536,0,0) = some P768L35536S0O0.box := by decide +kernel
theorem sourceP768L35536S3O0 : source (768,35536,3,0) = some P768L35536S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,35528,13,0) ∨ k = (768,35528,20,0) ∨ k = (768,35528,21,0) ∨ k = (768,35531,1,0) ∨ k = (768,35531,2,0) ∨ k = (768,35531,8,0) ∨ k = (768,35531,13,0) ∨ k = (768,35531,14,0) ∨ k = (768,35531,24,0) ∨ k = (768,35531,25,0) ∨ k = (768,35531,26,0) ∨ k = (768,35534,0,0) ∨ k = (768,35534,3,0) ∨ k = (768,35534,8,0) ∨ k = (768,35536,0,0) ∨ k = (768,35536,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L35528S13O0.box = b := Option.some.inj (sourceP768L35528S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0284.rowP768L35528S13O0 p w inside
  · subst k
    have same : P768L35528S20O0.box = b := Option.some.inj (sourceP768L35528S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0284.rowP768L35528S20O0 p w inside
  · subst k
    have same : P768L35528S21O0.box = b := Option.some.inj (sourceP768L35528S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0284.rowP768L35528S21O0 p w inside
  · subst k
    have same : P768L35531S1O0.box = b := Option.some.inj (sourceP768L35531S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0284.rowP768L35531S1O0 p w inside
  · subst k
    have same : P768L35531S2O0.box = b := Option.some.inj (sourceP768L35531S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0284.rowP768L35531S2O0 p w inside
  · subst k
    have same : P768L35531S8O0.box = b := Option.some.inj (sourceP768L35531S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0284.rowP768L35531S8O0 p w inside
  · subst k
    have same : P768L35531S13O0.box = b := Option.some.inj (sourceP768L35531S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0284.rowP768L35531S13O0 p w inside
  · subst k
    have same : P768L35531S14O0.box = b := Option.some.inj (sourceP768L35531S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0284.rowP768L35531S14O0 p w inside
  · subst k
    have same : P768L35531S24O0.box = b := Option.some.inj (sourceP768L35531S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0284.rowP768L35531S24O0 p w inside
  · subst k
    have same : P768L35531S25O0.box = b := Option.some.inj (sourceP768L35531S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0284.rowP768L35531S25O0 p w inside
  · subst k
    have same : P768L35531S26O0.box = b := Option.some.inj (sourceP768L35531S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0284.rowP768L35531S26O0 p w inside
  · subst k
    have same : P768L35534S0O0.box = b := Option.some.inj (sourceP768L35534S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0284.rowP768L35534S0O0 p w inside
  · subst k
    have same : P768L35534S3O0.box = b := Option.some.inj (sourceP768L35534S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0284.rowP768L35534S3O0 p w inside
  · subst k
    have same : P768L35534S8O0.box = b := Option.some.inj (sourceP768L35534S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0284.rowP768L35534S8O0 p w inside
  · subst k
    have same : P768L35536S0O0.box = b := Option.some.inj (sourceP768L35536S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0284.rowP768L35536S0O0 p w inside
  · subst k
    have same : P768L35536S3O0.box = b := Option.some.inj (sourceP768L35536S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0284.rowP768L35536S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0284
