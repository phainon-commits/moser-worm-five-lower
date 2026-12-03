import Cloud.Route.Crop.AppliedLinksPart0848Block0014
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((848,4040,0,0),P848L4040S0O0.box),((848,4055,5,0),P848L4055S5O0.box),((848,4066,5,0),P848L4066S5O0.box),((848,4213,0,0),P848L4213S0O0.box),((848,4231,0,0),P848L4231S0O0.box),((848,4231,1,0),P848L4231S1O0.box),((848,4253,0,0),P848L4253S0O0.box),((848,4253,1,0),P848L4253S1O0.box),((848,4253,2,0),P848L4253S2O0.box),((848,4253,3,0),P848L4253S3O0.box),((848,4253,4,0),P848L4253S4O0.box),((848,4253,5,0),P848L4253S5O0.box),((848,4253,6,0),P848L4253S6O0.box),((848,4253,7,0),P848L4253S7O0.box),((848,4256,2,0),P848L4256S2O0.box),((848,4271,0,0),P848L4271S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP848L4040S0O0 : source (848,4040,0,0) = some P848L4040S0O0.box := by decide +kernel
theorem sourceP848L4055S5O0 : source (848,4055,5,0) = some P848L4055S5O0.box := by decide +kernel
theorem sourceP848L4066S5O0 : source (848,4066,5,0) = some P848L4066S5O0.box := by decide +kernel
theorem sourceP848L4213S0O0 : source (848,4213,0,0) = some P848L4213S0O0.box := by decide +kernel
theorem sourceP848L4231S0O0 : source (848,4231,0,0) = some P848L4231S0O0.box := by decide +kernel
theorem sourceP848L4231S1O0 : source (848,4231,1,0) = some P848L4231S1O0.box := by decide +kernel
theorem sourceP848L4253S0O0 : source (848,4253,0,0) = some P848L4253S0O0.box := by decide +kernel
theorem sourceP848L4253S1O0 : source (848,4253,1,0) = some P848L4253S1O0.box := by decide +kernel
theorem sourceP848L4253S2O0 : source (848,4253,2,0) = some P848L4253S2O0.box := by decide +kernel
theorem sourceP848L4253S3O0 : source (848,4253,3,0) = some P848L4253S3O0.box := by decide +kernel
theorem sourceP848L4253S4O0 : source (848,4253,4,0) = some P848L4253S4O0.box := by decide +kernel
theorem sourceP848L4253S5O0 : source (848,4253,5,0) = some P848L4253S5O0.box := by decide +kernel
theorem sourceP848L4253S6O0 : source (848,4253,6,0) = some P848L4253S6O0.box := by decide +kernel
theorem sourceP848L4253S7O0 : source (848,4253,7,0) = some P848L4253S7O0.box := by decide +kernel
theorem sourceP848L4256S2O0 : source (848,4256,2,0) = some P848L4256S2O0.box := by decide +kernel
theorem sourceP848L4271S0O0 : source (848,4271,0,0) = some P848L4271S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (848,4040,0,0) ∨ k = (848,4055,5,0) ∨ k = (848,4066,5,0) ∨ k = (848,4213,0,0) ∨ k = (848,4231,0,0) ∨ k = (848,4231,1,0) ∨ k = (848,4253,0,0) ∨ k = (848,4253,1,0) ∨ k = (848,4253,2,0) ∨ k = (848,4253,3,0) ∨ k = (848,4253,4,0) ∨ k = (848,4253,5,0) ∨ k = (848,4253,6,0) ∨ k = (848,4253,7,0) ∨ k = (848,4256,2,0) ∨ k = (848,4271,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0848.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P848L4040S0O0.box = b := Option.some.inj (sourceP848L4040S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0014.rowP848L4040S0O0 p w inside
  · subst k
    have same : P848L4055S5O0.box = b := Option.some.inj (sourceP848L4055S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0014.rowP848L4055S5O0 p w inside
  · subst k
    have same : P848L4066S5O0.box = b := Option.some.inj (sourceP848L4066S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0014.rowP848L4066S5O0 p w inside
  · subst k
    have same : P848L4213S0O0.box = b := Option.some.inj (sourceP848L4213S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0014.rowP848L4213S0O0 p w inside
  · subst k
    have same : P848L4231S0O0.box = b := Option.some.inj (sourceP848L4231S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0014.rowP848L4231S0O0 p w inside
  · subst k
    have same : P848L4231S1O0.box = b := Option.some.inj (sourceP848L4231S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0014.rowP848L4231S1O0 p w inside
  · subst k
    have same : P848L4253S0O0.box = b := Option.some.inj (sourceP848L4253S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0014.rowP848L4253S0O0 p w inside
  · subst k
    have same : P848L4253S1O0.box = b := Option.some.inj (sourceP848L4253S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0014.rowP848L4253S1O0 p w inside
  · subst k
    have same : P848L4253S2O0.box = b := Option.some.inj (sourceP848L4253S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0014.rowP848L4253S2O0 p w inside
  · subst k
    have same : P848L4253S3O0.box = b := Option.some.inj (sourceP848L4253S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0014.rowP848L4253S3O0 p w inside
  · subst k
    have same : P848L4253S4O0.box = b := Option.some.inj (sourceP848L4253S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0014.rowP848L4253S4O0 p w inside
  · subst k
    have same : P848L4253S5O0.box = b := Option.some.inj (sourceP848L4253S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0014.rowP848L4253S5O0 p w inside
  · subst k
    have same : P848L4253S6O0.box = b := Option.some.inj (sourceP848L4253S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0014.rowP848L4253S6O0 p w inside
  · subst k
    have same : P848L4253S7O0.box = b := Option.some.inj (sourceP848L4253S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0014.rowP848L4253S7O0 p w inside
  · subst k
    have same : P848L4256S2O0.box = b := Option.some.inj (sourceP848L4256S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0014.rowP848L4256S2O0 p w inside
  · subst k
    have same : P848L4271S0O0.box = b := Option.some.inj (sourceP848L4271S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0014.rowP848L4271S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0014
