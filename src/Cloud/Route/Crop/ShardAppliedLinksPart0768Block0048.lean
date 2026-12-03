import Cloud.Route.Crop.AppliedLinksPart0768Block0048
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0048
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,23349,2,0),P768L23349S2O0.box),((768,23349,3,0),P768L23349S3O0.box),((768,23349,4,0),P768L23349S4O0.box),((768,23363,0,0),P768L23363S0O0.box),((768,23363,1,0),P768L23363S1O0.box),((768,23363,2,0),P768L23363S2O0.box),((768,23363,4,0),P768L23363S4O0.box),((768,23363,8,0),P768L23363S8O0.box),((768,23363,9,0),P768L23363S9O0.box),((768,23363,10,0),P768L23363S10O0.box),((768,23363,11,0),P768L23363S11O0.box),((768,23363,12,0),P768L23363S12O0.box),((768,23376,0,0),P768L23376S0O0.box),((768,23376,1,0),P768L23376S1O0.box),((768,23376,2,0),P768L23376S2O0.box),((768,23376,3,0),P768L23376S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L23349S2O0 : source (768,23349,2,0) = some P768L23349S2O0.box := by decide +kernel
theorem sourceP768L23349S3O0 : source (768,23349,3,0) = some P768L23349S3O0.box := by decide +kernel
theorem sourceP768L23349S4O0 : source (768,23349,4,0) = some P768L23349S4O0.box := by decide +kernel
theorem sourceP768L23363S0O0 : source (768,23363,0,0) = some P768L23363S0O0.box := by decide +kernel
theorem sourceP768L23363S1O0 : source (768,23363,1,0) = some P768L23363S1O0.box := by decide +kernel
theorem sourceP768L23363S2O0 : source (768,23363,2,0) = some P768L23363S2O0.box := by decide +kernel
theorem sourceP768L23363S4O0 : source (768,23363,4,0) = some P768L23363S4O0.box := by decide +kernel
theorem sourceP768L23363S8O0 : source (768,23363,8,0) = some P768L23363S8O0.box := by decide +kernel
theorem sourceP768L23363S9O0 : source (768,23363,9,0) = some P768L23363S9O0.box := by decide +kernel
theorem sourceP768L23363S10O0 : source (768,23363,10,0) = some P768L23363S10O0.box := by decide +kernel
theorem sourceP768L23363S11O0 : source (768,23363,11,0) = some P768L23363S11O0.box := by decide +kernel
theorem sourceP768L23363S12O0 : source (768,23363,12,0) = some P768L23363S12O0.box := by decide +kernel
theorem sourceP768L23376S0O0 : source (768,23376,0,0) = some P768L23376S0O0.box := by decide +kernel
theorem sourceP768L23376S1O0 : source (768,23376,1,0) = some P768L23376S1O0.box := by decide +kernel
theorem sourceP768L23376S2O0 : source (768,23376,2,0) = some P768L23376S2O0.box := by decide +kernel
theorem sourceP768L23376S3O0 : source (768,23376,3,0) = some P768L23376S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,23349,2,0) ∨ k = (768,23349,3,0) ∨ k = (768,23349,4,0) ∨ k = (768,23363,0,0) ∨ k = (768,23363,1,0) ∨ k = (768,23363,2,0) ∨ k = (768,23363,4,0) ∨ k = (768,23363,8,0) ∨ k = (768,23363,9,0) ∨ k = (768,23363,10,0) ∨ k = (768,23363,11,0) ∨ k = (768,23363,12,0) ∨ k = (768,23376,0,0) ∨ k = (768,23376,1,0) ∨ k = (768,23376,2,0) ∨ k = (768,23376,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L23349S2O0.box = b := Option.some.inj (sourceP768L23349S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0048.rowP768L23349S2O0 p w inside
  · subst k
    have same : P768L23349S3O0.box = b := Option.some.inj (sourceP768L23349S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0048.rowP768L23349S3O0 p w inside
  · subst k
    have same : P768L23349S4O0.box = b := Option.some.inj (sourceP768L23349S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0048.rowP768L23349S4O0 p w inside
  · subst k
    have same : P768L23363S0O0.box = b := Option.some.inj (sourceP768L23363S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0048.rowP768L23363S0O0 p w inside
  · subst k
    have same : P768L23363S1O0.box = b := Option.some.inj (sourceP768L23363S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0048.rowP768L23363S1O0 p w inside
  · subst k
    have same : P768L23363S2O0.box = b := Option.some.inj (sourceP768L23363S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0048.rowP768L23363S2O0 p w inside
  · subst k
    have same : P768L23363S4O0.box = b := Option.some.inj (sourceP768L23363S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0048.rowP768L23363S4O0 p w inside
  · subst k
    have same : P768L23363S8O0.box = b := Option.some.inj (sourceP768L23363S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0048.rowP768L23363S8O0 p w inside
  · subst k
    have same : P768L23363S9O0.box = b := Option.some.inj (sourceP768L23363S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0048.rowP768L23363S9O0 p w inside
  · subst k
    have same : P768L23363S10O0.box = b := Option.some.inj (sourceP768L23363S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0048.rowP768L23363S10O0 p w inside
  · subst k
    have same : P768L23363S11O0.box = b := Option.some.inj (sourceP768L23363S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0048.rowP768L23363S11O0 p w inside
  · subst k
    have same : P768L23363S12O0.box = b := Option.some.inj (sourceP768L23363S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0048.rowP768L23363S12O0 p w inside
  · subst k
    have same : P768L23376S0O0.box = b := Option.some.inj (sourceP768L23376S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0048.rowP768L23376S0O0 p w inside
  · subst k
    have same : P768L23376S1O0.box = b := Option.some.inj (sourceP768L23376S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0048.rowP768L23376S1O0 p w inside
  · subst k
    have same : P768L23376S2O0.box = b := Option.some.inj (sourceP768L23376S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0048.rowP768L23376S2O0 p w inside
  · subst k
    have same : P768L23376S3O0.box = b := Option.some.inj (sourceP768L23376S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0048.rowP768L23376S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0048
