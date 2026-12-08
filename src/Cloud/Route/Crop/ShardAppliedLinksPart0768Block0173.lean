import Cloud.Route.Crop.AppliedLinksPart0768Block0173
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0173
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,28548,1,0),P768L28548S1O0.box),((768,28550,1,0),P768L28550S1O0.box),((768,28558,0,0),P768L28558S0O0.box),((768,28560,0,0),P768L28560S0O0.box),((768,28560,2,0),P768L28560S2O0.box),((768,28569,0,0),P768L28569S0O0.box),((768,28569,3,0),P768L28569S3O0.box),((768,28569,5,0),P768L28569S5O0.box),((768,28569,10,0),P768L28569S10O0.box),((768,28572,0,0),P768L28572S0O0.box),((768,28575,3,0),P768L28575S3O0.box),((768,28591,0,0),P768L28591S0O0.box),((768,28591,3,0),P768L28591S3O0.box),((768,28604,1,0),P768L28604S1O0.box),((768,28604,2,0),P768L28604S2O0.box),((768,28613,0,0),P768L28613S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L28548S1O0 : source (768,28548,1,0) = some P768L28548S1O0.box := by decide +kernel
theorem sourceP768L28550S1O0 : source (768,28550,1,0) = some P768L28550S1O0.box := by decide +kernel
theorem sourceP768L28558S0O0 : source (768,28558,0,0) = some P768L28558S0O0.box := by decide +kernel
theorem sourceP768L28560S0O0 : source (768,28560,0,0) = some P768L28560S0O0.box := by decide +kernel
theorem sourceP768L28560S2O0 : source (768,28560,2,0) = some P768L28560S2O0.box := by decide +kernel
theorem sourceP768L28569S0O0 : source (768,28569,0,0) = some P768L28569S0O0.box := by decide +kernel
theorem sourceP768L28569S3O0 : source (768,28569,3,0) = some P768L28569S3O0.box := by decide +kernel
theorem sourceP768L28569S5O0 : source (768,28569,5,0) = some P768L28569S5O0.box := by decide +kernel
theorem sourceP768L28569S10O0 : source (768,28569,10,0) = some P768L28569S10O0.box := by decide +kernel
theorem sourceP768L28572S0O0 : source (768,28572,0,0) = some P768L28572S0O0.box := by decide +kernel
theorem sourceP768L28575S3O0 : source (768,28575,3,0) = some P768L28575S3O0.box := by decide +kernel
theorem sourceP768L28591S0O0 : source (768,28591,0,0) = some P768L28591S0O0.box := by decide +kernel
theorem sourceP768L28591S3O0 : source (768,28591,3,0) = some P768L28591S3O0.box := by decide +kernel
theorem sourceP768L28604S1O0 : source (768,28604,1,0) = some P768L28604S1O0.box := by decide +kernel
theorem sourceP768L28604S2O0 : source (768,28604,2,0) = some P768L28604S2O0.box := by decide +kernel
theorem sourceP768L28613S0O0 : source (768,28613,0,0) = some P768L28613S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,28548,1,0) ∨ k = (768,28550,1,0) ∨ k = (768,28558,0,0) ∨ k = (768,28560,0,0) ∨ k = (768,28560,2,0) ∨ k = (768,28569,0,0) ∨ k = (768,28569,3,0) ∨ k = (768,28569,5,0) ∨ k = (768,28569,10,0) ∨ k = (768,28572,0,0) ∨ k = (768,28575,3,0) ∨ k = (768,28591,0,0) ∨ k = (768,28591,3,0) ∨ k = (768,28604,1,0) ∨ k = (768,28604,2,0) ∨ k = (768,28613,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L28548S1O0.box = b := Option.some.inj (sourceP768L28548S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0173.rowP768L28548S1O0 p w inside
  · subst k
    have same : P768L28550S1O0.box = b := Option.some.inj (sourceP768L28550S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0173.rowP768L28550S1O0 p w inside
  · subst k
    have same : P768L28558S0O0.box = b := Option.some.inj (sourceP768L28558S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0173.rowP768L28558S0O0 p w inside
  · subst k
    have same : P768L28560S0O0.box = b := Option.some.inj (sourceP768L28560S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0173.rowP768L28560S0O0 p w inside
  · subst k
    have same : P768L28560S2O0.box = b := Option.some.inj (sourceP768L28560S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0173.rowP768L28560S2O0 p w inside
  · subst k
    have same : P768L28569S0O0.box = b := Option.some.inj (sourceP768L28569S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0173.rowP768L28569S0O0 p w inside
  · subst k
    have same : P768L28569S3O0.box = b := Option.some.inj (sourceP768L28569S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0173.rowP768L28569S3O0 p w inside
  · subst k
    have same : P768L28569S5O0.box = b := Option.some.inj (sourceP768L28569S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0173.rowP768L28569S5O0 p w inside
  · subst k
    have same : P768L28569S10O0.box = b := Option.some.inj (sourceP768L28569S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0173.rowP768L28569S10O0 p w inside
  · subst k
    have same : P768L28572S0O0.box = b := Option.some.inj (sourceP768L28572S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0173.rowP768L28572S0O0 p w inside
  · subst k
    have same : P768L28575S3O0.box = b := Option.some.inj (sourceP768L28575S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0173.rowP768L28575S3O0 p w inside
  · subst k
    have same : P768L28591S0O0.box = b := Option.some.inj (sourceP768L28591S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0173.rowP768L28591S0O0 p w inside
  · subst k
    have same : P768L28591S3O0.box = b := Option.some.inj (sourceP768L28591S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0173.rowP768L28591S3O0 p w inside
  · subst k
    have same : P768L28604S1O0.box = b := Option.some.inj (sourceP768L28604S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0173.rowP768L28604S1O0 p w inside
  · subst k
    have same : P768L28604S2O0.box = b := Option.some.inj (sourceP768L28604S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0173.rowP768L28604S2O0 p w inside
  · subst k
    have same : P768L28613S0O0.box = b := Option.some.inj (sourceP768L28613S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0173.rowP768L28613S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0173
