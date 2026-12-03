import Cloud.Route.Crop.AppliedLinksPart0768Block0297
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0297
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,36735,5,0),P768L36735S5O0.box),((768,36747,0,0),P768L36747S0O0.box),((768,36748,0,0),P768L36748S0O0.box),((768,36770,11,0),P768L36770S11O0.box),((768,36773,5,0),P768L36773S5O0.box),((768,36966,0,0),P768L36966S0O0.box),((768,36966,1,0),P768L36966S1O0.box),((768,36975,2,0),P768L36975S2O0.box),((768,36975,3,0),P768L36975S3O0.box),((768,37072,0,0),P768L37072S0O0.box),((768,37096,0,0),P768L37096S0O0.box),((768,37386,1,0),P768L37386S1O0.box),((768,37386,2,0),P768L37386S2O0.box),((768,37439,2,0),P768L37439S2O0.box),((768,37444,0,0),P768L37444S0O0.box),((768,37444,1,0),P768L37444S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L36735S5O0 : source (768,36735,5,0) = some P768L36735S5O0.box := by decide +kernel
theorem sourceP768L36747S0O0 : source (768,36747,0,0) = some P768L36747S0O0.box := by decide +kernel
theorem sourceP768L36748S0O0 : source (768,36748,0,0) = some P768L36748S0O0.box := by decide +kernel
theorem sourceP768L36770S11O0 : source (768,36770,11,0) = some P768L36770S11O0.box := by decide +kernel
theorem sourceP768L36773S5O0 : source (768,36773,5,0) = some P768L36773S5O0.box := by decide +kernel
theorem sourceP768L36966S0O0 : source (768,36966,0,0) = some P768L36966S0O0.box := by decide +kernel
theorem sourceP768L36966S1O0 : source (768,36966,1,0) = some P768L36966S1O0.box := by decide +kernel
theorem sourceP768L36975S2O0 : source (768,36975,2,0) = some P768L36975S2O0.box := by decide +kernel
theorem sourceP768L36975S3O0 : source (768,36975,3,0) = some P768L36975S3O0.box := by decide +kernel
theorem sourceP768L37072S0O0 : source (768,37072,0,0) = some P768L37072S0O0.box := by decide +kernel
theorem sourceP768L37096S0O0 : source (768,37096,0,0) = some P768L37096S0O0.box := by decide +kernel
theorem sourceP768L37386S1O0 : source (768,37386,1,0) = some P768L37386S1O0.box := by decide +kernel
theorem sourceP768L37386S2O0 : source (768,37386,2,0) = some P768L37386S2O0.box := by decide +kernel
theorem sourceP768L37439S2O0 : source (768,37439,2,0) = some P768L37439S2O0.box := by decide +kernel
theorem sourceP768L37444S0O0 : source (768,37444,0,0) = some P768L37444S0O0.box := by decide +kernel
theorem sourceP768L37444S1O0 : source (768,37444,1,0) = some P768L37444S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,36735,5,0) ∨ k = (768,36747,0,0) ∨ k = (768,36748,0,0) ∨ k = (768,36770,11,0) ∨ k = (768,36773,5,0) ∨ k = (768,36966,0,0) ∨ k = (768,36966,1,0) ∨ k = (768,36975,2,0) ∨ k = (768,36975,3,0) ∨ k = (768,37072,0,0) ∨ k = (768,37096,0,0) ∨ k = (768,37386,1,0) ∨ k = (768,37386,2,0) ∨ k = (768,37439,2,0) ∨ k = (768,37444,0,0) ∨ k = (768,37444,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L36735S5O0.box = b := Option.some.inj (sourceP768L36735S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0297.rowP768L36735S5O0 p w inside
  · subst k
    have same : P768L36747S0O0.box = b := Option.some.inj (sourceP768L36747S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0297.rowP768L36747S0O0 p w inside
  · subst k
    have same : P768L36748S0O0.box = b := Option.some.inj (sourceP768L36748S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0297.rowP768L36748S0O0 p w inside
  · subst k
    have same : P768L36770S11O0.box = b := Option.some.inj (sourceP768L36770S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0297.rowP768L36770S11O0 p w inside
  · subst k
    have same : P768L36773S5O0.box = b := Option.some.inj (sourceP768L36773S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0297.rowP768L36773S5O0 p w inside
  · subst k
    have same : P768L36966S0O0.box = b := Option.some.inj (sourceP768L36966S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0297.rowP768L36966S0O0 p w inside
  · subst k
    have same : P768L36966S1O0.box = b := Option.some.inj (sourceP768L36966S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0297.rowP768L36966S1O0 p w inside
  · subst k
    have same : P768L36975S2O0.box = b := Option.some.inj (sourceP768L36975S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0297.rowP768L36975S2O0 p w inside
  · subst k
    have same : P768L36975S3O0.box = b := Option.some.inj (sourceP768L36975S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0297.rowP768L36975S3O0 p w inside
  · subst k
    have same : P768L37072S0O0.box = b := Option.some.inj (sourceP768L37072S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0297.rowP768L37072S0O0 p w inside
  · subst k
    have same : P768L37096S0O0.box = b := Option.some.inj (sourceP768L37096S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0297.rowP768L37096S0O0 p w inside
  · subst k
    have same : P768L37386S1O0.box = b := Option.some.inj (sourceP768L37386S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0297.rowP768L37386S1O0 p w inside
  · subst k
    have same : P768L37386S2O0.box = b := Option.some.inj (sourceP768L37386S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0297.rowP768L37386S2O0 p w inside
  · subst k
    have same : P768L37439S2O0.box = b := Option.some.inj (sourceP768L37439S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0297.rowP768L37439S2O0 p w inside
  · subst k
    have same : P768L37444S0O0.box = b := Option.some.inj (sourceP768L37444S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0297.rowP768L37444S0O0 p w inside
  · subst k
    have same : P768L37444S1O0.box = b := Option.some.inj (sourceP768L37444S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0297.rowP768L37444S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0297
