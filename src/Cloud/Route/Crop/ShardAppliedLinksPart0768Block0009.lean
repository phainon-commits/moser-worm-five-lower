import Cloud.Route.Crop.AppliedLinksPart0768Block0009
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,6283,0,0),P768L6283S0O0.box),((768,6283,1,0),P768L6283S1O0.box),((768,6513,0,0),P768L6513S0O0.box),((768,6516,1,0),P768L6516S1O0.box),((768,6545,2,0),P768L6545S2O0.box),((768,6545,3,0),P768L6545S3O0.box),((768,6553,0,0),P768L6553S0O0.box),((768,6553,2,0),P768L6553S2O0.box),((768,6553,3,0),P768L6553S3O0.box),((768,6643,0,0),P768L6643S0O0.box),((768,6643,1,0),P768L6643S1O0.box),((768,6643,2,0),P768L6643S2O0.box),((768,6643,3,0),P768L6643S3O0.box),((768,6695,0,0),P768L6695S0O0.box),((768,6870,5,0),P768L6870S5O0.box),((768,6941,0,0),P768L6941S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L6283S0O0 : source (768,6283,0,0) = some P768L6283S0O0.box := by decide +kernel
theorem sourceP768L6283S1O0 : source (768,6283,1,0) = some P768L6283S1O0.box := by decide +kernel
theorem sourceP768L6513S0O0 : source (768,6513,0,0) = some P768L6513S0O0.box := by decide +kernel
theorem sourceP768L6516S1O0 : source (768,6516,1,0) = some P768L6516S1O0.box := by decide +kernel
theorem sourceP768L6545S2O0 : source (768,6545,2,0) = some P768L6545S2O0.box := by decide +kernel
theorem sourceP768L6545S3O0 : source (768,6545,3,0) = some P768L6545S3O0.box := by decide +kernel
theorem sourceP768L6553S0O0 : source (768,6553,0,0) = some P768L6553S0O0.box := by decide +kernel
theorem sourceP768L6553S2O0 : source (768,6553,2,0) = some P768L6553S2O0.box := by decide +kernel
theorem sourceP768L6553S3O0 : source (768,6553,3,0) = some P768L6553S3O0.box := by decide +kernel
theorem sourceP768L6643S0O0 : source (768,6643,0,0) = some P768L6643S0O0.box := by decide +kernel
theorem sourceP768L6643S1O0 : source (768,6643,1,0) = some P768L6643S1O0.box := by decide +kernel
theorem sourceP768L6643S2O0 : source (768,6643,2,0) = some P768L6643S2O0.box := by decide +kernel
theorem sourceP768L6643S3O0 : source (768,6643,3,0) = some P768L6643S3O0.box := by decide +kernel
theorem sourceP768L6695S0O0 : source (768,6695,0,0) = some P768L6695S0O0.box := by decide +kernel
theorem sourceP768L6870S5O0 : source (768,6870,5,0) = some P768L6870S5O0.box := by decide +kernel
theorem sourceP768L6941S0O0 : source (768,6941,0,0) = some P768L6941S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,6283,0,0) ∨ k = (768,6283,1,0) ∨ k = (768,6513,0,0) ∨ k = (768,6516,1,0) ∨ k = (768,6545,2,0) ∨ k = (768,6545,3,0) ∨ k = (768,6553,0,0) ∨ k = (768,6553,2,0) ∨ k = (768,6553,3,0) ∨ k = (768,6643,0,0) ∨ k = (768,6643,1,0) ∨ k = (768,6643,2,0) ∨ k = (768,6643,3,0) ∨ k = (768,6695,0,0) ∨ k = (768,6870,5,0) ∨ k = (768,6941,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L6283S0O0.box = b := Option.some.inj (sourceP768L6283S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0009.rowP768L6283S0O0 p w inside
  · subst k
    have same : P768L6283S1O0.box = b := Option.some.inj (sourceP768L6283S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0009.rowP768L6283S1O0 p w inside
  · subst k
    have same : P768L6513S0O0.box = b := Option.some.inj (sourceP768L6513S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0009.rowP768L6513S0O0 p w inside
  · subst k
    have same : P768L6516S1O0.box = b := Option.some.inj (sourceP768L6516S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0009.rowP768L6516S1O0 p w inside
  · subst k
    have same : P768L6545S2O0.box = b := Option.some.inj (sourceP768L6545S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0009.rowP768L6545S2O0 p w inside
  · subst k
    have same : P768L6545S3O0.box = b := Option.some.inj (sourceP768L6545S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0009.rowP768L6545S3O0 p w inside
  · subst k
    have same : P768L6553S0O0.box = b := Option.some.inj (sourceP768L6553S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0009.rowP768L6553S0O0 p w inside
  · subst k
    have same : P768L6553S2O0.box = b := Option.some.inj (sourceP768L6553S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0009.rowP768L6553S2O0 p w inside
  · subst k
    have same : P768L6553S3O0.box = b := Option.some.inj (sourceP768L6553S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0009.rowP768L6553S3O0 p w inside
  · subst k
    have same : P768L6643S0O0.box = b := Option.some.inj (sourceP768L6643S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0009.rowP768L6643S0O0 p w inside
  · subst k
    have same : P768L6643S1O0.box = b := Option.some.inj (sourceP768L6643S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0009.rowP768L6643S1O0 p w inside
  · subst k
    have same : P768L6643S2O0.box = b := Option.some.inj (sourceP768L6643S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0009.rowP768L6643S2O0 p w inside
  · subst k
    have same : P768L6643S3O0.box = b := Option.some.inj (sourceP768L6643S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0009.rowP768L6643S3O0 p w inside
  · subst k
    have same : P768L6695S0O0.box = b := Option.some.inj (sourceP768L6695S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0009.rowP768L6695S0O0 p w inside
  · subst k
    have same : P768L6870S5O0.box = b := Option.some.inj (sourceP768L6870S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0009.rowP768L6870S5O0 p w inside
  · subst k
    have same : P768L6941S0O0.box = b := Option.some.inj (sourceP768L6941S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0009.rowP768L6941S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0009
