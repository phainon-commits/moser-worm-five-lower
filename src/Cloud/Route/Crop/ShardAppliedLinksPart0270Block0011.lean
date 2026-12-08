import Cloud.Route.Crop.AppliedLinksPart0270Block0011
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,7825,14,0),P270L7825S14O0.box),((270,7826,0,0),P270L7826S0O0.box),((270,7826,1,0),P270L7826S1O0.box),((270,7826,7,0),P270L7826S7O0.box),((270,7828,15,0),P270L7828S15O0.box),((270,7830,0,0),P270L7830S0O0.box),((270,7830,4,0),P270L7830S4O0.box),((270,7830,7,0),P270L7830S7O0.box),((270,7831,0,0),P270L7831S0O0.box),((270,7831,1,0),P270L7831S1O0.box),((270,7832,0,0),P270L7832S0O0.box),((270,7832,7,0),P270L7832S7O0.box),((270,7834,0,0),P270L7834S0O0.box),((270,7834,1,0),P270L7834S1O0.box),((270,7835,5,0),P270L7835S5O0.box),((270,7844,0,0),P270L7844S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L7825S14O0 : source (270,7825,14,0) = some P270L7825S14O0.box := by decide +kernel
theorem sourceP270L7826S0O0 : source (270,7826,0,0) = some P270L7826S0O0.box := by decide +kernel
theorem sourceP270L7826S1O0 : source (270,7826,1,0) = some P270L7826S1O0.box := by decide +kernel
theorem sourceP270L7826S7O0 : source (270,7826,7,0) = some P270L7826S7O0.box := by decide +kernel
theorem sourceP270L7828S15O0 : source (270,7828,15,0) = some P270L7828S15O0.box := by decide +kernel
theorem sourceP270L7830S0O0 : source (270,7830,0,0) = some P270L7830S0O0.box := by decide +kernel
theorem sourceP270L7830S4O0 : source (270,7830,4,0) = some P270L7830S4O0.box := by decide +kernel
theorem sourceP270L7830S7O0 : source (270,7830,7,0) = some P270L7830S7O0.box := by decide +kernel
theorem sourceP270L7831S0O0 : source (270,7831,0,0) = some P270L7831S0O0.box := by decide +kernel
theorem sourceP270L7831S1O0 : source (270,7831,1,0) = some P270L7831S1O0.box := by decide +kernel
theorem sourceP270L7832S0O0 : source (270,7832,0,0) = some P270L7832S0O0.box := by decide +kernel
theorem sourceP270L7832S7O0 : source (270,7832,7,0) = some P270L7832S7O0.box := by decide +kernel
theorem sourceP270L7834S0O0 : source (270,7834,0,0) = some P270L7834S0O0.box := by decide +kernel
theorem sourceP270L7834S1O0 : source (270,7834,1,0) = some P270L7834S1O0.box := by decide +kernel
theorem sourceP270L7835S5O0 : source (270,7835,5,0) = some P270L7835S5O0.box := by decide +kernel
theorem sourceP270L7844S0O0 : source (270,7844,0,0) = some P270L7844S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,7825,14,0) ∨ k = (270,7826,0,0) ∨ k = (270,7826,1,0) ∨ k = (270,7826,7,0) ∨ k = (270,7828,15,0) ∨ k = (270,7830,0,0) ∨ k = (270,7830,4,0) ∨ k = (270,7830,7,0) ∨ k = (270,7831,0,0) ∨ k = (270,7831,1,0) ∨ k = (270,7832,0,0) ∨ k = (270,7832,7,0) ∨ k = (270,7834,0,0) ∨ k = (270,7834,1,0) ∨ k = (270,7835,5,0) ∨ k = (270,7844,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L7825S14O0.box = b := Option.some.inj (sourceP270L7825S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0011.rowP270L7825S14O0 p w inside
  · subst k
    have same : P270L7826S0O0.box = b := Option.some.inj (sourceP270L7826S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0011.rowP270L7826S0O0 p w inside
  · subst k
    have same : P270L7826S1O0.box = b := Option.some.inj (sourceP270L7826S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0011.rowP270L7826S1O0 p w inside
  · subst k
    have same : P270L7826S7O0.box = b := Option.some.inj (sourceP270L7826S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0011.rowP270L7826S7O0 p w inside
  · subst k
    have same : P270L7828S15O0.box = b := Option.some.inj (sourceP270L7828S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0011.rowP270L7828S15O0 p w inside
  · subst k
    have same : P270L7830S0O0.box = b := Option.some.inj (sourceP270L7830S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0011.rowP270L7830S0O0 p w inside
  · subst k
    have same : P270L7830S4O0.box = b := Option.some.inj (sourceP270L7830S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0011.rowP270L7830S4O0 p w inside
  · subst k
    have same : P270L7830S7O0.box = b := Option.some.inj (sourceP270L7830S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0011.rowP270L7830S7O0 p w inside
  · subst k
    have same : P270L7831S0O0.box = b := Option.some.inj (sourceP270L7831S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0011.rowP270L7831S0O0 p w inside
  · subst k
    have same : P270L7831S1O0.box = b := Option.some.inj (sourceP270L7831S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0011.rowP270L7831S1O0 p w inside
  · subst k
    have same : P270L7832S0O0.box = b := Option.some.inj (sourceP270L7832S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0011.rowP270L7832S0O0 p w inside
  · subst k
    have same : P270L7832S7O0.box = b := Option.some.inj (sourceP270L7832S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0011.rowP270L7832S7O0 p w inside
  · subst k
    have same : P270L7834S0O0.box = b := Option.some.inj (sourceP270L7834S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0011.rowP270L7834S0O0 p w inside
  · subst k
    have same : P270L7834S1O0.box = b := Option.some.inj (sourceP270L7834S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0011.rowP270L7834S1O0 p w inside
  · subst k
    have same : P270L7835S5O0.box = b := Option.some.inj (sourceP270L7835S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0011.rowP270L7835S5O0 p w inside
  · subst k
    have same : P270L7844S0O0.box = b := Option.some.inj (sourceP270L7844S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0011.rowP270L7844S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0011
