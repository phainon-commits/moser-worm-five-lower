import Cloud.Route.Crop.AppliedLinksPart0768Block0227
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0227
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,30393,9,0),P768L30393S9O0.box),((768,30393,10,0),P768L30393S10O0.box),((768,30393,11,0),P768L30393S11O0.box),((768,30393,26,0),P768L30393S26O0.box),((768,30393,36,0),P768L30393S36O0.box),((768,30393,39,0),P768L30393S39O0.box),((768,30393,40,0),P768L30393S40O0.box),((768,30394,1,0),P768L30394S1O0.box),((768,30397,0,0),P768L30397S0O0.box),((768,30397,8,0),P768L30397S8O0.box),((768,30397,11,0),P768L30397S11O0.box),((768,30397,12,0),P768L30397S12O0.box),((768,30397,25,0),P768L30397S25O0.box),((768,30407,0,0),P768L30407S0O0.box),((768,30407,1,0),P768L30407S1O0.box),((768,30407,3,0),P768L30407S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L30393S9O0 : source (768,30393,9,0) = some P768L30393S9O0.box := by decide +kernel
theorem sourceP768L30393S10O0 : source (768,30393,10,0) = some P768L30393S10O0.box := by decide +kernel
theorem sourceP768L30393S11O0 : source (768,30393,11,0) = some P768L30393S11O0.box := by decide +kernel
theorem sourceP768L30393S26O0 : source (768,30393,26,0) = some P768L30393S26O0.box := by decide +kernel
theorem sourceP768L30393S36O0 : source (768,30393,36,0) = some P768L30393S36O0.box := by decide +kernel
theorem sourceP768L30393S39O0 : source (768,30393,39,0) = some P768L30393S39O0.box := by decide +kernel
theorem sourceP768L30393S40O0 : source (768,30393,40,0) = some P768L30393S40O0.box := by decide +kernel
theorem sourceP768L30394S1O0 : source (768,30394,1,0) = some P768L30394S1O0.box := by decide +kernel
theorem sourceP768L30397S0O0 : source (768,30397,0,0) = some P768L30397S0O0.box := by decide +kernel
theorem sourceP768L30397S8O0 : source (768,30397,8,0) = some P768L30397S8O0.box := by decide +kernel
theorem sourceP768L30397S11O0 : source (768,30397,11,0) = some P768L30397S11O0.box := by decide +kernel
theorem sourceP768L30397S12O0 : source (768,30397,12,0) = some P768L30397S12O0.box := by decide +kernel
theorem sourceP768L30397S25O0 : source (768,30397,25,0) = some P768L30397S25O0.box := by decide +kernel
theorem sourceP768L30407S0O0 : source (768,30407,0,0) = some P768L30407S0O0.box := by decide +kernel
theorem sourceP768L30407S1O0 : source (768,30407,1,0) = some P768L30407S1O0.box := by decide +kernel
theorem sourceP768L30407S3O0 : source (768,30407,3,0) = some P768L30407S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,30393,9,0) ∨ k = (768,30393,10,0) ∨ k = (768,30393,11,0) ∨ k = (768,30393,26,0) ∨ k = (768,30393,36,0) ∨ k = (768,30393,39,0) ∨ k = (768,30393,40,0) ∨ k = (768,30394,1,0) ∨ k = (768,30397,0,0) ∨ k = (768,30397,8,0) ∨ k = (768,30397,11,0) ∨ k = (768,30397,12,0) ∨ k = (768,30397,25,0) ∨ k = (768,30407,0,0) ∨ k = (768,30407,1,0) ∨ k = (768,30407,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L30393S9O0.box = b := Option.some.inj (sourceP768L30393S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0227.rowP768L30393S9O0 p w inside
  · subst k
    have same : P768L30393S10O0.box = b := Option.some.inj (sourceP768L30393S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0227.rowP768L30393S10O0 p w inside
  · subst k
    have same : P768L30393S11O0.box = b := Option.some.inj (sourceP768L30393S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0227.rowP768L30393S11O0 p w inside
  · subst k
    have same : P768L30393S26O0.box = b := Option.some.inj (sourceP768L30393S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0227.rowP768L30393S26O0 p w inside
  · subst k
    have same : P768L30393S36O0.box = b := Option.some.inj (sourceP768L30393S36O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0227.rowP768L30393S36O0 p w inside
  · subst k
    have same : P768L30393S39O0.box = b := Option.some.inj (sourceP768L30393S39O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0227.rowP768L30393S39O0 p w inside
  · subst k
    have same : P768L30393S40O0.box = b := Option.some.inj (sourceP768L30393S40O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0227.rowP768L30393S40O0 p w inside
  · subst k
    have same : P768L30394S1O0.box = b := Option.some.inj (sourceP768L30394S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0227.rowP768L30394S1O0 p w inside
  · subst k
    have same : P768L30397S0O0.box = b := Option.some.inj (sourceP768L30397S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0227.rowP768L30397S0O0 p w inside
  · subst k
    have same : P768L30397S8O0.box = b := Option.some.inj (sourceP768L30397S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0227.rowP768L30397S8O0 p w inside
  · subst k
    have same : P768L30397S11O0.box = b := Option.some.inj (sourceP768L30397S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0227.rowP768L30397S11O0 p w inside
  · subst k
    have same : P768L30397S12O0.box = b := Option.some.inj (sourceP768L30397S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0227.rowP768L30397S12O0 p w inside
  · subst k
    have same : P768L30397S25O0.box = b := Option.some.inj (sourceP768L30397S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0227.rowP768L30397S25O0 p w inside
  · subst k
    have same : P768L30407S0O0.box = b := Option.some.inj (sourceP768L30407S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0227.rowP768L30407S0O0 p w inside
  · subst k
    have same : P768L30407S1O0.box = b := Option.some.inj (sourceP768L30407S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0227.rowP768L30407S1O0 p w inside
  · subst k
    have same : P768L30407S3O0.box = b := Option.some.inj (sourceP768L30407S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0227.rowP768L30407S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0227
