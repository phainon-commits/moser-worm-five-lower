import Cloud.Route.Crop.AppliedLinksPart0768Block0025
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0025
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,15125,21,0),P768L15125S21O0.box),((768,15125,23,0),P768L15125S23O0.box),((768,15125,24,0),P768L15125S24O0.box),((768,15156,1,0),P768L15156S1O0.box),((768,15156,2,0),P768L15156S2O0.box),((768,15186,2,0),P768L15186S2O0.box),((768,15191,0,0),P768L15191S0O0.box),((768,15191,1,0),P768L15191S1O0.box),((768,15213,0,0),P768L15213S0O0.box),((768,15213,1,0),P768L15213S1O0.box),((768,15213,2,0),P768L15213S2O0.box),((768,15213,6,0),P768L15213S6O0.box),((768,15213,7,0),P768L15213S7O0.box),((768,15213,9,0),P768L15213S9O0.box),((768,15213,10,0),P768L15213S10O0.box),((768,15222,0,0),P768L15222S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L15125S21O0 : source (768,15125,21,0) = some P768L15125S21O0.box := by decide +kernel
theorem sourceP768L15125S23O0 : source (768,15125,23,0) = some P768L15125S23O0.box := by decide +kernel
theorem sourceP768L15125S24O0 : source (768,15125,24,0) = some P768L15125S24O0.box := by decide +kernel
theorem sourceP768L15156S1O0 : source (768,15156,1,0) = some P768L15156S1O0.box := by decide +kernel
theorem sourceP768L15156S2O0 : source (768,15156,2,0) = some P768L15156S2O0.box := by decide +kernel
theorem sourceP768L15186S2O0 : source (768,15186,2,0) = some P768L15186S2O0.box := by decide +kernel
theorem sourceP768L15191S0O0 : source (768,15191,0,0) = some P768L15191S0O0.box := by decide +kernel
theorem sourceP768L15191S1O0 : source (768,15191,1,0) = some P768L15191S1O0.box := by decide +kernel
theorem sourceP768L15213S0O0 : source (768,15213,0,0) = some P768L15213S0O0.box := by decide +kernel
theorem sourceP768L15213S1O0 : source (768,15213,1,0) = some P768L15213S1O0.box := by decide +kernel
theorem sourceP768L15213S2O0 : source (768,15213,2,0) = some P768L15213S2O0.box := by decide +kernel
theorem sourceP768L15213S6O0 : source (768,15213,6,0) = some P768L15213S6O0.box := by decide +kernel
theorem sourceP768L15213S7O0 : source (768,15213,7,0) = some P768L15213S7O0.box := by decide +kernel
theorem sourceP768L15213S9O0 : source (768,15213,9,0) = some P768L15213S9O0.box := by decide +kernel
theorem sourceP768L15213S10O0 : source (768,15213,10,0) = some P768L15213S10O0.box := by decide +kernel
theorem sourceP768L15222S0O0 : source (768,15222,0,0) = some P768L15222S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,15125,21,0) ∨ k = (768,15125,23,0) ∨ k = (768,15125,24,0) ∨ k = (768,15156,1,0) ∨ k = (768,15156,2,0) ∨ k = (768,15186,2,0) ∨ k = (768,15191,0,0) ∨ k = (768,15191,1,0) ∨ k = (768,15213,0,0) ∨ k = (768,15213,1,0) ∨ k = (768,15213,2,0) ∨ k = (768,15213,6,0) ∨ k = (768,15213,7,0) ∨ k = (768,15213,9,0) ∨ k = (768,15213,10,0) ∨ k = (768,15222,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L15125S21O0.box = b := Option.some.inj (sourceP768L15125S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0025.rowP768L15125S21O0 p w inside
  · subst k
    have same : P768L15125S23O0.box = b := Option.some.inj (sourceP768L15125S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0025.rowP768L15125S23O0 p w inside
  · subst k
    have same : P768L15125S24O0.box = b := Option.some.inj (sourceP768L15125S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0025.rowP768L15125S24O0 p w inside
  · subst k
    have same : P768L15156S1O0.box = b := Option.some.inj (sourceP768L15156S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0025.rowP768L15156S1O0 p w inside
  · subst k
    have same : P768L15156S2O0.box = b := Option.some.inj (sourceP768L15156S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0025.rowP768L15156S2O0 p w inside
  · subst k
    have same : P768L15186S2O0.box = b := Option.some.inj (sourceP768L15186S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0025.rowP768L15186S2O0 p w inside
  · subst k
    have same : P768L15191S0O0.box = b := Option.some.inj (sourceP768L15191S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0025.rowP768L15191S0O0 p w inside
  · subst k
    have same : P768L15191S1O0.box = b := Option.some.inj (sourceP768L15191S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0025.rowP768L15191S1O0 p w inside
  · subst k
    have same : P768L15213S0O0.box = b := Option.some.inj (sourceP768L15213S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0025.rowP768L15213S0O0 p w inside
  · subst k
    have same : P768L15213S1O0.box = b := Option.some.inj (sourceP768L15213S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0025.rowP768L15213S1O0 p w inside
  · subst k
    have same : P768L15213S2O0.box = b := Option.some.inj (sourceP768L15213S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0025.rowP768L15213S2O0 p w inside
  · subst k
    have same : P768L15213S6O0.box = b := Option.some.inj (sourceP768L15213S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0025.rowP768L15213S6O0 p w inside
  · subst k
    have same : P768L15213S7O0.box = b := Option.some.inj (sourceP768L15213S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0025.rowP768L15213S7O0 p w inside
  · subst k
    have same : P768L15213S9O0.box = b := Option.some.inj (sourceP768L15213S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0025.rowP768L15213S9O0 p w inside
  · subst k
    have same : P768L15213S10O0.box = b := Option.some.inj (sourceP768L15213S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0025.rowP768L15213S10O0 p w inside
  · subst k
    have same : P768L15222S0O0.box = b := Option.some.inj (sourceP768L15222S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0025.rowP768L15222S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0025
