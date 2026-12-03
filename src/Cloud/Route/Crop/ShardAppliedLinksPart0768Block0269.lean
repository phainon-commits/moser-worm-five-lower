import Cloud.Route.Crop.AppliedLinksPart0768Block0269
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0269
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,34871,27,0),P768L34871S27O0.box),((768,34872,3,0),P768L34872S3O0.box),((768,34872,4,0),P768L34872S4O0.box),((768,34872,5,0),P768L34872S5O0.box),((768,34872,6,0),P768L34872S6O0.box),((768,34872,9,0),P768L34872S9O0.box),((768,34872,11,0),P768L34872S11O0.box),((768,34874,0,0),P768L34874S0O0.box),((768,34874,1,0),P768L34874S1O0.box),((768,34874,15,0),P768L34874S15O0.box),((768,34874,28,0),P768L34874S28O0.box),((768,34874,29,0),P768L34874S29O0.box),((768,34874,30,0),P768L34874S30O0.box),((768,34874,31,0),P768L34874S31O0.box),((768,34874,36,0),P768L34874S36O0.box),((768,34874,47,0),P768L34874S47O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L34871S27O0 : source (768,34871,27,0) = some P768L34871S27O0.box := by decide +kernel
theorem sourceP768L34872S3O0 : source (768,34872,3,0) = some P768L34872S3O0.box := by decide +kernel
theorem sourceP768L34872S4O0 : source (768,34872,4,0) = some P768L34872S4O0.box := by decide +kernel
theorem sourceP768L34872S5O0 : source (768,34872,5,0) = some P768L34872S5O0.box := by decide +kernel
theorem sourceP768L34872S6O0 : source (768,34872,6,0) = some P768L34872S6O0.box := by decide +kernel
theorem sourceP768L34872S9O0 : source (768,34872,9,0) = some P768L34872S9O0.box := by decide +kernel
theorem sourceP768L34872S11O0 : source (768,34872,11,0) = some P768L34872S11O0.box := by decide +kernel
theorem sourceP768L34874S0O0 : source (768,34874,0,0) = some P768L34874S0O0.box := by decide +kernel
theorem sourceP768L34874S1O0 : source (768,34874,1,0) = some P768L34874S1O0.box := by decide +kernel
theorem sourceP768L34874S15O0 : source (768,34874,15,0) = some P768L34874S15O0.box := by decide +kernel
theorem sourceP768L34874S28O0 : source (768,34874,28,0) = some P768L34874S28O0.box := by decide +kernel
theorem sourceP768L34874S29O0 : source (768,34874,29,0) = some P768L34874S29O0.box := by decide +kernel
theorem sourceP768L34874S30O0 : source (768,34874,30,0) = some P768L34874S30O0.box := by decide +kernel
theorem sourceP768L34874S31O0 : source (768,34874,31,0) = some P768L34874S31O0.box := by decide +kernel
theorem sourceP768L34874S36O0 : source (768,34874,36,0) = some P768L34874S36O0.box := by decide +kernel
theorem sourceP768L34874S47O0 : source (768,34874,47,0) = some P768L34874S47O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,34871,27,0) ∨ k = (768,34872,3,0) ∨ k = (768,34872,4,0) ∨ k = (768,34872,5,0) ∨ k = (768,34872,6,0) ∨ k = (768,34872,9,0) ∨ k = (768,34872,11,0) ∨ k = (768,34874,0,0) ∨ k = (768,34874,1,0) ∨ k = (768,34874,15,0) ∨ k = (768,34874,28,0) ∨ k = (768,34874,29,0) ∨ k = (768,34874,30,0) ∨ k = (768,34874,31,0) ∨ k = (768,34874,36,0) ∨ k = (768,34874,47,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L34871S27O0.box = b := Option.some.inj (sourceP768L34871S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0269.rowP768L34871S27O0 p w inside
  · subst k
    have same : P768L34872S3O0.box = b := Option.some.inj (sourceP768L34872S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0269.rowP768L34872S3O0 p w inside
  · subst k
    have same : P768L34872S4O0.box = b := Option.some.inj (sourceP768L34872S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0269.rowP768L34872S4O0 p w inside
  · subst k
    have same : P768L34872S5O0.box = b := Option.some.inj (sourceP768L34872S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0269.rowP768L34872S5O0 p w inside
  · subst k
    have same : P768L34872S6O0.box = b := Option.some.inj (sourceP768L34872S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0269.rowP768L34872S6O0 p w inside
  · subst k
    have same : P768L34872S9O0.box = b := Option.some.inj (sourceP768L34872S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0269.rowP768L34872S9O0 p w inside
  · subst k
    have same : P768L34872S11O0.box = b := Option.some.inj (sourceP768L34872S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0269.rowP768L34872S11O0 p w inside
  · subst k
    have same : P768L34874S0O0.box = b := Option.some.inj (sourceP768L34874S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0269.rowP768L34874S0O0 p w inside
  · subst k
    have same : P768L34874S1O0.box = b := Option.some.inj (sourceP768L34874S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0269.rowP768L34874S1O0 p w inside
  · subst k
    have same : P768L34874S15O0.box = b := Option.some.inj (sourceP768L34874S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0269.rowP768L34874S15O0 p w inside
  · subst k
    have same : P768L34874S28O0.box = b := Option.some.inj (sourceP768L34874S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0269.rowP768L34874S28O0 p w inside
  · subst k
    have same : P768L34874S29O0.box = b := Option.some.inj (sourceP768L34874S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0269.rowP768L34874S29O0 p w inside
  · subst k
    have same : P768L34874S30O0.box = b := Option.some.inj (sourceP768L34874S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0269.rowP768L34874S30O0 p w inside
  · subst k
    have same : P768L34874S31O0.box = b := Option.some.inj (sourceP768L34874S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0269.rowP768L34874S31O0 p w inside
  · subst k
    have same : P768L34874S36O0.box = b := Option.some.inj (sourceP768L34874S36O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0269.rowP768L34874S36O0 p w inside
  · subst k
    have same : P768L34874S47O0.box = b := Option.some.inj (sourceP768L34874S47O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0269.rowP768L34874S47O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0269
