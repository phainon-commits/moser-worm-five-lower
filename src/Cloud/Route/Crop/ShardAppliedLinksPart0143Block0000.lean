import Cloud.Route.Crop.AppliedLinksPart0143Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0143Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((143,518,0,0),P143L518S0O0.box),((143,518,1,0),P143L518S1O0.box),((143,518,2,0),P143L518S2O0.box),((143,521,0,0),P143L521S0O0.box),((143,521,1,0),P143L521S1O0.box),((143,647,0,0),P143L647S0O0.box),((143,647,1,0),P143L647S1O0.box),((143,647,2,0),P143L647S2O0.box),((143,647,4,0),P143L647S4O0.box),((143,647,5,0),P143L647S5O0.box),((143,647,7,0),P143L647S7O0.box),((143,647,9,0),P143L647S9O0.box),((143,647,10,0),P143L647S10O0.box),((143,647,11,0),P143L647S11O0.box),((143,1173,0,0),P143L1173S0O0.box),((143,1173,1,0),P143L1173S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP143L518S0O0 : source (143,518,0,0) = some P143L518S0O0.box := by decide +kernel
theorem sourceP143L518S1O0 : source (143,518,1,0) = some P143L518S1O0.box := by decide +kernel
theorem sourceP143L518S2O0 : source (143,518,2,0) = some P143L518S2O0.box := by decide +kernel
theorem sourceP143L521S0O0 : source (143,521,0,0) = some P143L521S0O0.box := by decide +kernel
theorem sourceP143L521S1O0 : source (143,521,1,0) = some P143L521S1O0.box := by decide +kernel
theorem sourceP143L647S0O0 : source (143,647,0,0) = some P143L647S0O0.box := by decide +kernel
theorem sourceP143L647S1O0 : source (143,647,1,0) = some P143L647S1O0.box := by decide +kernel
theorem sourceP143L647S2O0 : source (143,647,2,0) = some P143L647S2O0.box := by decide +kernel
theorem sourceP143L647S4O0 : source (143,647,4,0) = some P143L647S4O0.box := by decide +kernel
theorem sourceP143L647S5O0 : source (143,647,5,0) = some P143L647S5O0.box := by decide +kernel
theorem sourceP143L647S7O0 : source (143,647,7,0) = some P143L647S7O0.box := by decide +kernel
theorem sourceP143L647S9O0 : source (143,647,9,0) = some P143L647S9O0.box := by decide +kernel
theorem sourceP143L647S10O0 : source (143,647,10,0) = some P143L647S10O0.box := by decide +kernel
theorem sourceP143L647S11O0 : source (143,647,11,0) = some P143L647S11O0.box := by decide +kernel
theorem sourceP143L1173S0O0 : source (143,1173,0,0) = some P143L1173S0O0.box := by decide +kernel
theorem sourceP143L1173S1O0 : source (143,1173,1,0) = some P143L1173S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (143,518,0,0) ∨ k = (143,518,1,0) ∨ k = (143,518,2,0) ∨ k = (143,521,0,0) ∨ k = (143,521,1,0) ∨ k = (143,647,0,0) ∨ k = (143,647,1,0) ∨ k = (143,647,2,0) ∨ k = (143,647,4,0) ∨ k = (143,647,5,0) ∨ k = (143,647,7,0) ∨ k = (143,647,9,0) ∨ k = (143,647,10,0) ∨ k = (143,647,11,0) ∨ k = (143,1173,0,0) ∨ k = (143,1173,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0143.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P143L518S0O0.box = b := Option.some.inj (sourceP143L518S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0000.rowP143L518S0O0 p w inside
  · subst k
    have same : P143L518S1O0.box = b := Option.some.inj (sourceP143L518S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0000.rowP143L518S1O0 p w inside
  · subst k
    have same : P143L518S2O0.box = b := Option.some.inj (sourceP143L518S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0000.rowP143L518S2O0 p w inside
  · subst k
    have same : P143L521S0O0.box = b := Option.some.inj (sourceP143L521S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0000.rowP143L521S0O0 p w inside
  · subst k
    have same : P143L521S1O0.box = b := Option.some.inj (sourceP143L521S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0000.rowP143L521S1O0 p w inside
  · subst k
    have same : P143L647S0O0.box = b := Option.some.inj (sourceP143L647S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0000.rowP143L647S0O0 p w inside
  · subst k
    have same : P143L647S1O0.box = b := Option.some.inj (sourceP143L647S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0000.rowP143L647S1O0 p w inside
  · subst k
    have same : P143L647S2O0.box = b := Option.some.inj (sourceP143L647S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0000.rowP143L647S2O0 p w inside
  · subst k
    have same : P143L647S4O0.box = b := Option.some.inj (sourceP143L647S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0000.rowP143L647S4O0 p w inside
  · subst k
    have same : P143L647S5O0.box = b := Option.some.inj (sourceP143L647S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0000.rowP143L647S5O0 p w inside
  · subst k
    have same : P143L647S7O0.box = b := Option.some.inj (sourceP143L647S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0000.rowP143L647S7O0 p w inside
  · subst k
    have same : P143L647S9O0.box = b := Option.some.inj (sourceP143L647S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0000.rowP143L647S9O0 p w inside
  · subst k
    have same : P143L647S10O0.box = b := Option.some.inj (sourceP143L647S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0000.rowP143L647S10O0 p w inside
  · subst k
    have same : P143L647S11O0.box = b := Option.some.inj (sourceP143L647S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0000.rowP143L647S11O0 p w inside
  · subst k
    have same : P143L1173S0O0.box = b := Option.some.inj (sourceP143L1173S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0000.rowP143L1173S0O0 p w inside
  · subst k
    have same : P143L1173S1O0.box = b := Option.some.inj (sourceP143L1173S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0143Block0000.rowP143L1173S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0143Block0000
