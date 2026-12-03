import Cloud.Route.Crop.AppliedLinksPart0332Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0332Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((332,34,0,0),P332L34S0O0.box),((332,34,11,0),P332L34S11O0.box),((332,34,12,0),P332L34S12O0.box),((332,164,0,0),P332L164S0O0.box),((332,164,1,0),P332L164S1O0.box),((332,164,2,0),P332L164S2O0.box),((332,499,1,0),P332L499S1O0.box),((332,621,1,0),P332L621S1O0.box),((332,627,0,0),P332L627S0O0.box),((332,627,1,0),P332L627S1O0.box),((332,630,1,0),P332L630S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP332L34S0O0 : source (332,34,0,0) = some P332L34S0O0.box := by decide +kernel
theorem sourceP332L34S11O0 : source (332,34,11,0) = some P332L34S11O0.box := by decide +kernel
theorem sourceP332L34S12O0 : source (332,34,12,0) = some P332L34S12O0.box := by decide +kernel
theorem sourceP332L164S0O0 : source (332,164,0,0) = some P332L164S0O0.box := by decide +kernel
theorem sourceP332L164S1O0 : source (332,164,1,0) = some P332L164S1O0.box := by decide +kernel
theorem sourceP332L164S2O0 : source (332,164,2,0) = some P332L164S2O0.box := by decide +kernel
theorem sourceP332L499S1O0 : source (332,499,1,0) = some P332L499S1O0.box := by decide +kernel
theorem sourceP332L621S1O0 : source (332,621,1,0) = some P332L621S1O0.box := by decide +kernel
theorem sourceP332L627S0O0 : source (332,627,0,0) = some P332L627S0O0.box := by decide +kernel
theorem sourceP332L627S1O0 : source (332,627,1,0) = some P332L627S1O0.box := by decide +kernel
theorem sourceP332L630S1O0 : source (332,630,1,0) = some P332L630S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (332,34,0,0) ∨ k = (332,34,11,0) ∨ k = (332,34,12,0) ∨ k = (332,164,0,0) ∨ k = (332,164,1,0) ∨ k = (332,164,2,0) ∨ k = (332,499,1,0) ∨ k = (332,621,1,0) ∨ k = (332,627,0,0) ∨ k = (332,627,1,0) ∨ k = (332,630,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0332.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · subst k
    have same : P332L34S0O0.box = b := Option.some.inj (sourceP332L34S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0332Block0000.rowP332L34S0O0 p w inside
  · subst k
    have same : P332L34S11O0.box = b := Option.some.inj (sourceP332L34S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0332Block0000.rowP332L34S11O0 p w inside
  · subst k
    have same : P332L34S12O0.box = b := Option.some.inj (sourceP332L34S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0332Block0000.rowP332L34S12O0 p w inside
  · subst k
    have same : P332L164S0O0.box = b := Option.some.inj (sourceP332L164S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0332Block0000.rowP332L164S0O0 p w inside
  · subst k
    have same : P332L164S1O0.box = b := Option.some.inj (sourceP332L164S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0332Block0000.rowP332L164S1O0 p w inside
  · subst k
    have same : P332L164S2O0.box = b := Option.some.inj (sourceP332L164S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0332Block0000.rowP332L164S2O0 p w inside
  · subst k
    have same : P332L499S1O0.box = b := Option.some.inj (sourceP332L499S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0332Block0000.rowP332L499S1O0 p w inside
  · subst k
    have same : P332L621S1O0.box = b := Option.some.inj (sourceP332L621S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0332Block0000.rowP332L621S1O0 p w inside
  · subst k
    have same : P332L627S0O0.box = b := Option.some.inj (sourceP332L627S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0332Block0000.rowP332L627S0O0 p w inside
  · subst k
    have same : P332L627S1O0.box = b := Option.some.inj (sourceP332L627S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0332Block0000.rowP332L627S1O0 p w inside
  · subst k
    have same : P332L630S1O0.box = b := Option.some.inj (sourceP332L630S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0332Block0000.rowP332L630S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0332Block0000
