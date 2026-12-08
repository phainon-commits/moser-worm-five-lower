import Cloud.Route.Crop.AppliedLinksPart0768Block0040
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0040
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,23180,10,0),P768L23180S10O0.box),((768,23199,0,0),P768L23199S0O0.box),((768,23199,1,0),P768L23199S1O0.box),((768,23199,2,0),P768L23199S2O0.box),((768,23199,3,0),P768L23199S3O0.box),((768,23199,4,0),P768L23199S4O0.box),((768,23199,9,0),P768L23199S9O0.box),((768,23199,10,0),P768L23199S10O0.box),((768,23199,11,0),P768L23199S11O0.box),((768,23199,12,0),P768L23199S12O0.box),((768,23199,22,0),P768L23199S22O0.box),((768,23199,23,0),P768L23199S23O0.box),((768,23199,26,0),P768L23199S26O0.box),((768,23199,27,0),P768L23199S27O0.box),((768,23199,30,0),P768L23199S30O0.box),((768,23201,0,0),P768L23201S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L23180S10O0 : source (768,23180,10,0) = some P768L23180S10O0.box := by decide +kernel
theorem sourceP768L23199S0O0 : source (768,23199,0,0) = some P768L23199S0O0.box := by decide +kernel
theorem sourceP768L23199S1O0 : source (768,23199,1,0) = some P768L23199S1O0.box := by decide +kernel
theorem sourceP768L23199S2O0 : source (768,23199,2,0) = some P768L23199S2O0.box := by decide +kernel
theorem sourceP768L23199S3O0 : source (768,23199,3,0) = some P768L23199S3O0.box := by decide +kernel
theorem sourceP768L23199S4O0 : source (768,23199,4,0) = some P768L23199S4O0.box := by decide +kernel
theorem sourceP768L23199S9O0 : source (768,23199,9,0) = some P768L23199S9O0.box := by decide +kernel
theorem sourceP768L23199S10O0 : source (768,23199,10,0) = some P768L23199S10O0.box := by decide +kernel
theorem sourceP768L23199S11O0 : source (768,23199,11,0) = some P768L23199S11O0.box := by decide +kernel
theorem sourceP768L23199S12O0 : source (768,23199,12,0) = some P768L23199S12O0.box := by decide +kernel
theorem sourceP768L23199S22O0 : source (768,23199,22,0) = some P768L23199S22O0.box := by decide +kernel
theorem sourceP768L23199S23O0 : source (768,23199,23,0) = some P768L23199S23O0.box := by decide +kernel
theorem sourceP768L23199S26O0 : source (768,23199,26,0) = some P768L23199S26O0.box := by decide +kernel
theorem sourceP768L23199S27O0 : source (768,23199,27,0) = some P768L23199S27O0.box := by decide +kernel
theorem sourceP768L23199S30O0 : source (768,23199,30,0) = some P768L23199S30O0.box := by decide +kernel
theorem sourceP768L23201S0O0 : source (768,23201,0,0) = some P768L23201S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,23180,10,0) ∨ k = (768,23199,0,0) ∨ k = (768,23199,1,0) ∨ k = (768,23199,2,0) ∨ k = (768,23199,3,0) ∨ k = (768,23199,4,0) ∨ k = (768,23199,9,0) ∨ k = (768,23199,10,0) ∨ k = (768,23199,11,0) ∨ k = (768,23199,12,0) ∨ k = (768,23199,22,0) ∨ k = (768,23199,23,0) ∨ k = (768,23199,26,0) ∨ k = (768,23199,27,0) ∨ k = (768,23199,30,0) ∨ k = (768,23201,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L23180S10O0.box = b := Option.some.inj (sourceP768L23180S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0040.rowP768L23180S10O0 p w inside
  · subst k
    have same : P768L23199S0O0.box = b := Option.some.inj (sourceP768L23199S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0040.rowP768L23199S0O0 p w inside
  · subst k
    have same : P768L23199S1O0.box = b := Option.some.inj (sourceP768L23199S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0040.rowP768L23199S1O0 p w inside
  · subst k
    have same : P768L23199S2O0.box = b := Option.some.inj (sourceP768L23199S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0040.rowP768L23199S2O0 p w inside
  · subst k
    have same : P768L23199S3O0.box = b := Option.some.inj (sourceP768L23199S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0040.rowP768L23199S3O0 p w inside
  · subst k
    have same : P768L23199S4O0.box = b := Option.some.inj (sourceP768L23199S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0040.rowP768L23199S4O0 p w inside
  · subst k
    have same : P768L23199S9O0.box = b := Option.some.inj (sourceP768L23199S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0040.rowP768L23199S9O0 p w inside
  · subst k
    have same : P768L23199S10O0.box = b := Option.some.inj (sourceP768L23199S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0040.rowP768L23199S10O0 p w inside
  · subst k
    have same : P768L23199S11O0.box = b := Option.some.inj (sourceP768L23199S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0040.rowP768L23199S11O0 p w inside
  · subst k
    have same : P768L23199S12O0.box = b := Option.some.inj (sourceP768L23199S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0040.rowP768L23199S12O0 p w inside
  · subst k
    have same : P768L23199S22O0.box = b := Option.some.inj (sourceP768L23199S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0040.rowP768L23199S22O0 p w inside
  · subst k
    have same : P768L23199S23O0.box = b := Option.some.inj (sourceP768L23199S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0040.rowP768L23199S23O0 p w inside
  · subst k
    have same : P768L23199S26O0.box = b := Option.some.inj (sourceP768L23199S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0040.rowP768L23199S26O0 p w inside
  · subst k
    have same : P768L23199S27O0.box = b := Option.some.inj (sourceP768L23199S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0040.rowP768L23199S27O0 p w inside
  · subst k
    have same : P768L23199S30O0.box = b := Option.some.inj (sourceP768L23199S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0040.rowP768L23199S30O0 p w inside
  · subst k
    have same : P768L23201S0O0.box = b := Option.some.inj (sourceP768L23201S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0040.rowP768L23201S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0040
