import Cloud.Route.Crop.AppliedLinksPart0768Block0168
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0168
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,28424,5,0),P768L28424S5O0.box),((768,28428,7,0),P768L28428S7O0.box),((768,28428,8,0),P768L28428S8O0.box),((768,28428,9,0),P768L28428S9O0.box),((768,28428,10,0),P768L28428S10O0.box),((768,28434,3,0),P768L28434S3O0.box),((768,28434,4,0),P768L28434S4O0.box),((768,28434,5,0),P768L28434S5O0.box),((768,28436,4,0),P768L28436S4O0.box),((768,28436,11,0),P768L28436S11O0.box),((768,28436,12,0),P768L28436S12O0.box),((768,28438,6,0),P768L28438S6O0.box),((768,28438,7,0),P768L28438S7O0.box),((768,28438,8,0),P768L28438S8O0.box),((768,28439,4,0),P768L28439S4O0.box),((768,28439,9,0),P768L28439S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L28424S5O0 : source (768,28424,5,0) = some P768L28424S5O0.box := by decide +kernel
theorem sourceP768L28428S7O0 : source (768,28428,7,0) = some P768L28428S7O0.box := by decide +kernel
theorem sourceP768L28428S8O0 : source (768,28428,8,0) = some P768L28428S8O0.box := by decide +kernel
theorem sourceP768L28428S9O0 : source (768,28428,9,0) = some P768L28428S9O0.box := by decide +kernel
theorem sourceP768L28428S10O0 : source (768,28428,10,0) = some P768L28428S10O0.box := by decide +kernel
theorem sourceP768L28434S3O0 : source (768,28434,3,0) = some P768L28434S3O0.box := by decide +kernel
theorem sourceP768L28434S4O0 : source (768,28434,4,0) = some P768L28434S4O0.box := by decide +kernel
theorem sourceP768L28434S5O0 : source (768,28434,5,0) = some P768L28434S5O0.box := by decide +kernel
theorem sourceP768L28436S4O0 : source (768,28436,4,0) = some P768L28436S4O0.box := by decide +kernel
theorem sourceP768L28436S11O0 : source (768,28436,11,0) = some P768L28436S11O0.box := by decide +kernel
theorem sourceP768L28436S12O0 : source (768,28436,12,0) = some P768L28436S12O0.box := by decide +kernel
theorem sourceP768L28438S6O0 : source (768,28438,6,0) = some P768L28438S6O0.box := by decide +kernel
theorem sourceP768L28438S7O0 : source (768,28438,7,0) = some P768L28438S7O0.box := by decide +kernel
theorem sourceP768L28438S8O0 : source (768,28438,8,0) = some P768L28438S8O0.box := by decide +kernel
theorem sourceP768L28439S4O0 : source (768,28439,4,0) = some P768L28439S4O0.box := by decide +kernel
theorem sourceP768L28439S9O0 : source (768,28439,9,0) = some P768L28439S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,28424,5,0) ∨ k = (768,28428,7,0) ∨ k = (768,28428,8,0) ∨ k = (768,28428,9,0) ∨ k = (768,28428,10,0) ∨ k = (768,28434,3,0) ∨ k = (768,28434,4,0) ∨ k = (768,28434,5,0) ∨ k = (768,28436,4,0) ∨ k = (768,28436,11,0) ∨ k = (768,28436,12,0) ∨ k = (768,28438,6,0) ∨ k = (768,28438,7,0) ∨ k = (768,28438,8,0) ∨ k = (768,28439,4,0) ∨ k = (768,28439,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L28424S5O0.box = b := Option.some.inj (sourceP768L28424S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0168.rowP768L28424S5O0 p w inside
  · subst k
    have same : P768L28428S7O0.box = b := Option.some.inj (sourceP768L28428S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0168.rowP768L28428S7O0 p w inside
  · subst k
    have same : P768L28428S8O0.box = b := Option.some.inj (sourceP768L28428S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0168.rowP768L28428S8O0 p w inside
  · subst k
    have same : P768L28428S9O0.box = b := Option.some.inj (sourceP768L28428S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0168.rowP768L28428S9O0 p w inside
  · subst k
    have same : P768L28428S10O0.box = b := Option.some.inj (sourceP768L28428S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0168.rowP768L28428S10O0 p w inside
  · subst k
    have same : P768L28434S3O0.box = b := Option.some.inj (sourceP768L28434S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0168.rowP768L28434S3O0 p w inside
  · subst k
    have same : P768L28434S4O0.box = b := Option.some.inj (sourceP768L28434S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0168.rowP768L28434S4O0 p w inside
  · subst k
    have same : P768L28434S5O0.box = b := Option.some.inj (sourceP768L28434S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0168.rowP768L28434S5O0 p w inside
  · subst k
    have same : P768L28436S4O0.box = b := Option.some.inj (sourceP768L28436S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0168.rowP768L28436S4O0 p w inside
  · subst k
    have same : P768L28436S11O0.box = b := Option.some.inj (sourceP768L28436S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0168.rowP768L28436S11O0 p w inside
  · subst k
    have same : P768L28436S12O0.box = b := Option.some.inj (sourceP768L28436S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0168.rowP768L28436S12O0 p w inside
  · subst k
    have same : P768L28438S6O0.box = b := Option.some.inj (sourceP768L28438S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0168.rowP768L28438S6O0 p w inside
  · subst k
    have same : P768L28438S7O0.box = b := Option.some.inj (sourceP768L28438S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0168.rowP768L28438S7O0 p w inside
  · subst k
    have same : P768L28438S8O0.box = b := Option.some.inj (sourceP768L28438S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0168.rowP768L28438S8O0 p w inside
  · subst k
    have same : P768L28439S4O0.box = b := Option.some.inj (sourceP768L28439S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0168.rowP768L28439S4O0 p w inside
  · subst k
    have same : P768L28439S9O0.box = b := Option.some.inj (sourceP768L28439S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0168.rowP768L28439S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0168
