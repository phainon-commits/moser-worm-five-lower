import Cloud.Route.Crop.AppliedLinksPart0768Block0292
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0292
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,36031,16,0),P768L36031S16O0.box),((768,36044,3,0),P768L36044S3O0.box),((768,36062,1,0),P768L36062S1O0.box),((768,36073,51,0),P768L36073S51O0.box),((768,36073,67,0),P768L36073S67O0.box),((768,36101,1,0),P768L36101S1O0.box),((768,36101,2,0),P768L36101S2O0.box),((768,36101,3,0),P768L36101S3O0.box),((768,36101,5,0),P768L36101S5O0.box),((768,36107,5,0),P768L36107S5O0.box),((768,36110,2,0),P768L36110S2O0.box),((768,36110,7,0),P768L36110S7O0.box),((768,36110,10,0),P768L36110S10O0.box),((768,36119,0,0),P768L36119S0O0.box),((768,36119,2,0),P768L36119S2O0.box),((768,36119,5,0),P768L36119S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L36031S16O0 : source (768,36031,16,0) = some P768L36031S16O0.box := by decide +kernel
theorem sourceP768L36044S3O0 : source (768,36044,3,0) = some P768L36044S3O0.box := by decide +kernel
theorem sourceP768L36062S1O0 : source (768,36062,1,0) = some P768L36062S1O0.box := by decide +kernel
theorem sourceP768L36073S51O0 : source (768,36073,51,0) = some P768L36073S51O0.box := by decide +kernel
theorem sourceP768L36073S67O0 : source (768,36073,67,0) = some P768L36073S67O0.box := by decide +kernel
theorem sourceP768L36101S1O0 : source (768,36101,1,0) = some P768L36101S1O0.box := by decide +kernel
theorem sourceP768L36101S2O0 : source (768,36101,2,0) = some P768L36101S2O0.box := by decide +kernel
theorem sourceP768L36101S3O0 : source (768,36101,3,0) = some P768L36101S3O0.box := by decide +kernel
theorem sourceP768L36101S5O0 : source (768,36101,5,0) = some P768L36101S5O0.box := by decide +kernel
theorem sourceP768L36107S5O0 : source (768,36107,5,0) = some P768L36107S5O0.box := by decide +kernel
theorem sourceP768L36110S2O0 : source (768,36110,2,0) = some P768L36110S2O0.box := by decide +kernel
theorem sourceP768L36110S7O0 : source (768,36110,7,0) = some P768L36110S7O0.box := by decide +kernel
theorem sourceP768L36110S10O0 : source (768,36110,10,0) = some P768L36110S10O0.box := by decide +kernel
theorem sourceP768L36119S0O0 : source (768,36119,0,0) = some P768L36119S0O0.box := by decide +kernel
theorem sourceP768L36119S2O0 : source (768,36119,2,0) = some P768L36119S2O0.box := by decide +kernel
theorem sourceP768L36119S5O0 : source (768,36119,5,0) = some P768L36119S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,36031,16,0) ∨ k = (768,36044,3,0) ∨ k = (768,36062,1,0) ∨ k = (768,36073,51,0) ∨ k = (768,36073,67,0) ∨ k = (768,36101,1,0) ∨ k = (768,36101,2,0) ∨ k = (768,36101,3,0) ∨ k = (768,36101,5,0) ∨ k = (768,36107,5,0) ∨ k = (768,36110,2,0) ∨ k = (768,36110,7,0) ∨ k = (768,36110,10,0) ∨ k = (768,36119,0,0) ∨ k = (768,36119,2,0) ∨ k = (768,36119,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L36031S16O0.box = b := Option.some.inj (sourceP768L36031S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0292.rowP768L36031S16O0 p w inside
  · subst k
    have same : P768L36044S3O0.box = b := Option.some.inj (sourceP768L36044S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0292.rowP768L36044S3O0 p w inside
  · subst k
    have same : P768L36062S1O0.box = b := Option.some.inj (sourceP768L36062S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0292.rowP768L36062S1O0 p w inside
  · subst k
    have same : P768L36073S51O0.box = b := Option.some.inj (sourceP768L36073S51O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0292.rowP768L36073S51O0 p w inside
  · subst k
    have same : P768L36073S67O0.box = b := Option.some.inj (sourceP768L36073S67O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0292.rowP768L36073S67O0 p w inside
  · subst k
    have same : P768L36101S1O0.box = b := Option.some.inj (sourceP768L36101S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0292.rowP768L36101S1O0 p w inside
  · subst k
    have same : P768L36101S2O0.box = b := Option.some.inj (sourceP768L36101S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0292.rowP768L36101S2O0 p w inside
  · subst k
    have same : P768L36101S3O0.box = b := Option.some.inj (sourceP768L36101S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0292.rowP768L36101S3O0 p w inside
  · subst k
    have same : P768L36101S5O0.box = b := Option.some.inj (sourceP768L36101S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0292.rowP768L36101S5O0 p w inside
  · subst k
    have same : P768L36107S5O0.box = b := Option.some.inj (sourceP768L36107S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0292.rowP768L36107S5O0 p w inside
  · subst k
    have same : P768L36110S2O0.box = b := Option.some.inj (sourceP768L36110S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0292.rowP768L36110S2O0 p w inside
  · subst k
    have same : P768L36110S7O0.box = b := Option.some.inj (sourceP768L36110S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0292.rowP768L36110S7O0 p w inside
  · subst k
    have same : P768L36110S10O0.box = b := Option.some.inj (sourceP768L36110S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0292.rowP768L36110S10O0 p w inside
  · subst k
    have same : P768L36119S0O0.box = b := Option.some.inj (sourceP768L36119S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0292.rowP768L36119S0O0 p w inside
  · subst k
    have same : P768L36119S2O0.box = b := Option.some.inj (sourceP768L36119S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0292.rowP768L36119S2O0 p w inside
  · subst k
    have same : P768L36119S5O0.box = b := Option.some.inj (sourceP768L36119S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0292.rowP768L36119S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0292
