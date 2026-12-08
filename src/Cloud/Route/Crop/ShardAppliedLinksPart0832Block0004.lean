import Cloud.Route.Crop.AppliedLinksPart0832Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0832Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((832,3513,4,0),P832L3513S4O0.box),((832,3514,4,0),P832L3514S4O0.box),((832,3693,16,0),P832L3693S16O0.box),((832,3837,1,0),P832L3837S1O0.box),((832,3837,2,0),P832L3837S2O0.box),((832,3873,1,0),P832L3873S1O0.box),((832,3924,1,0),P832L3924S1O0.box),((832,3924,2,0),P832L3924S2O0.box),((832,3924,7,0),P832L3924S7O0.box),((832,3946,1,0),P832L3946S1O0.box),((832,3946,4,0),P832L3946S4O0.box),((832,4294,30,0),P832L4294S30O0.box),((832,4294,32,0),P832L4294S32O0.box),((832,4294,33,0),P832L4294S33O0.box),((832,4295,25,0),P832L4295S25O0.box),((832,4303,0,0),P832L4303S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP832L3513S4O0 : source (832,3513,4,0) = some P832L3513S4O0.box := by decide +kernel
theorem sourceP832L3514S4O0 : source (832,3514,4,0) = some P832L3514S4O0.box := by decide +kernel
theorem sourceP832L3693S16O0 : source (832,3693,16,0) = some P832L3693S16O0.box := by decide +kernel
theorem sourceP832L3837S1O0 : source (832,3837,1,0) = some P832L3837S1O0.box := by decide +kernel
theorem sourceP832L3837S2O0 : source (832,3837,2,0) = some P832L3837S2O0.box := by decide +kernel
theorem sourceP832L3873S1O0 : source (832,3873,1,0) = some P832L3873S1O0.box := by decide +kernel
theorem sourceP832L3924S1O0 : source (832,3924,1,0) = some P832L3924S1O0.box := by decide +kernel
theorem sourceP832L3924S2O0 : source (832,3924,2,0) = some P832L3924S2O0.box := by decide +kernel
theorem sourceP832L3924S7O0 : source (832,3924,7,0) = some P832L3924S7O0.box := by decide +kernel
theorem sourceP832L3946S1O0 : source (832,3946,1,0) = some P832L3946S1O0.box := by decide +kernel
theorem sourceP832L3946S4O0 : source (832,3946,4,0) = some P832L3946S4O0.box := by decide +kernel
theorem sourceP832L4294S30O0 : source (832,4294,30,0) = some P832L4294S30O0.box := by decide +kernel
theorem sourceP832L4294S32O0 : source (832,4294,32,0) = some P832L4294S32O0.box := by decide +kernel
theorem sourceP832L4294S33O0 : source (832,4294,33,0) = some P832L4294S33O0.box := by decide +kernel
theorem sourceP832L4295S25O0 : source (832,4295,25,0) = some P832L4295S25O0.box := by decide +kernel
theorem sourceP832L4303S0O0 : source (832,4303,0,0) = some P832L4303S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (832,3513,4,0) ∨ k = (832,3514,4,0) ∨ k = (832,3693,16,0) ∨ k = (832,3837,1,0) ∨ k = (832,3837,2,0) ∨ k = (832,3873,1,0) ∨ k = (832,3924,1,0) ∨ k = (832,3924,2,0) ∨ k = (832,3924,7,0) ∨ k = (832,3946,1,0) ∨ k = (832,3946,4,0) ∨ k = (832,4294,30,0) ∨ k = (832,4294,32,0) ∨ k = (832,4294,33,0) ∨ k = (832,4295,25,0) ∨ k = (832,4303,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0832.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P832L3513S4O0.box = b := Option.some.inj (sourceP832L3513S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0004.rowP832L3513S4O0 p w inside
  · subst k
    have same : P832L3514S4O0.box = b := Option.some.inj (sourceP832L3514S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0004.rowP832L3514S4O0 p w inside
  · subst k
    have same : P832L3693S16O0.box = b := Option.some.inj (sourceP832L3693S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0004.rowP832L3693S16O0 p w inside
  · subst k
    have same : P832L3837S1O0.box = b := Option.some.inj (sourceP832L3837S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0004.rowP832L3837S1O0 p w inside
  · subst k
    have same : P832L3837S2O0.box = b := Option.some.inj (sourceP832L3837S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0004.rowP832L3837S2O0 p w inside
  · subst k
    have same : P832L3873S1O0.box = b := Option.some.inj (sourceP832L3873S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0004.rowP832L3873S1O0 p w inside
  · subst k
    have same : P832L3924S1O0.box = b := Option.some.inj (sourceP832L3924S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0004.rowP832L3924S1O0 p w inside
  · subst k
    have same : P832L3924S2O0.box = b := Option.some.inj (sourceP832L3924S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0004.rowP832L3924S2O0 p w inside
  · subst k
    have same : P832L3924S7O0.box = b := Option.some.inj (sourceP832L3924S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0004.rowP832L3924S7O0 p w inside
  · subst k
    have same : P832L3946S1O0.box = b := Option.some.inj (sourceP832L3946S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0004.rowP832L3946S1O0 p w inside
  · subst k
    have same : P832L3946S4O0.box = b := Option.some.inj (sourceP832L3946S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0004.rowP832L3946S4O0 p w inside
  · subst k
    have same : P832L4294S30O0.box = b := Option.some.inj (sourceP832L4294S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0004.rowP832L4294S30O0 p w inside
  · subst k
    have same : P832L4294S32O0.box = b := Option.some.inj (sourceP832L4294S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0004.rowP832L4294S32O0 p w inside
  · subst k
    have same : P832L4294S33O0.box = b := Option.some.inj (sourceP832L4294S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0004.rowP832L4294S33O0 p w inside
  · subst k
    have same : P832L4295S25O0.box = b := Option.some.inj (sourceP832L4295S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0004.rowP832L4295S25O0 p w inside
  · subst k
    have same : P832L4303S0O0.box = b := Option.some.inj (sourceP832L4303S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0004.rowP832L4303S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0832Block0004
