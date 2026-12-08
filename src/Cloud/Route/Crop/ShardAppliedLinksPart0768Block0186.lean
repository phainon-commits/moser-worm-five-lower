import Cloud.Route.Crop.AppliedLinksPart0768Block0186
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0186
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,28900,1,0),P768L28900S1O0.box),((768,28900,2,0),P768L28900S2O0.box),((768,28900,5,0),P768L28900S5O0.box),((768,28900,10,0),P768L28900S10O0.box),((768,28900,11,0),P768L28900S11O0.box),((768,28900,16,0),P768L28900S16O0.box),((768,28900,17,0),P768L28900S17O0.box),((768,28904,0,0),P768L28904S0O0.box),((768,28904,1,0),P768L28904S1O0.box),((768,28904,6,0),P768L28904S6O0.box),((768,28904,7,0),P768L28904S7O0.box),((768,28904,12,0),P768L28904S12O0.box),((768,28904,13,0),P768L28904S13O0.box),((768,28906,2,0),P768L28906S2O0.box),((768,28906,5,0),P768L28906S5O0.box),((768,28906,6,0),P768L28906S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L28900S1O0 : source (768,28900,1,0) = some P768L28900S1O0.box := by decide +kernel
theorem sourceP768L28900S2O0 : source (768,28900,2,0) = some P768L28900S2O0.box := by decide +kernel
theorem sourceP768L28900S5O0 : source (768,28900,5,0) = some P768L28900S5O0.box := by decide +kernel
theorem sourceP768L28900S10O0 : source (768,28900,10,0) = some P768L28900S10O0.box := by decide +kernel
theorem sourceP768L28900S11O0 : source (768,28900,11,0) = some P768L28900S11O0.box := by decide +kernel
theorem sourceP768L28900S16O0 : source (768,28900,16,0) = some P768L28900S16O0.box := by decide +kernel
theorem sourceP768L28900S17O0 : source (768,28900,17,0) = some P768L28900S17O0.box := by decide +kernel
theorem sourceP768L28904S0O0 : source (768,28904,0,0) = some P768L28904S0O0.box := by decide +kernel
theorem sourceP768L28904S1O0 : source (768,28904,1,0) = some P768L28904S1O0.box := by decide +kernel
theorem sourceP768L28904S6O0 : source (768,28904,6,0) = some P768L28904S6O0.box := by decide +kernel
theorem sourceP768L28904S7O0 : source (768,28904,7,0) = some P768L28904S7O0.box := by decide +kernel
theorem sourceP768L28904S12O0 : source (768,28904,12,0) = some P768L28904S12O0.box := by decide +kernel
theorem sourceP768L28904S13O0 : source (768,28904,13,0) = some P768L28904S13O0.box := by decide +kernel
theorem sourceP768L28906S2O0 : source (768,28906,2,0) = some P768L28906S2O0.box := by decide +kernel
theorem sourceP768L28906S5O0 : source (768,28906,5,0) = some P768L28906S5O0.box := by decide +kernel
theorem sourceP768L28906S6O0 : source (768,28906,6,0) = some P768L28906S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,28900,1,0) ∨ k = (768,28900,2,0) ∨ k = (768,28900,5,0) ∨ k = (768,28900,10,0) ∨ k = (768,28900,11,0) ∨ k = (768,28900,16,0) ∨ k = (768,28900,17,0) ∨ k = (768,28904,0,0) ∨ k = (768,28904,1,0) ∨ k = (768,28904,6,0) ∨ k = (768,28904,7,0) ∨ k = (768,28904,12,0) ∨ k = (768,28904,13,0) ∨ k = (768,28906,2,0) ∨ k = (768,28906,5,0) ∨ k = (768,28906,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L28900S1O0.box = b := Option.some.inj (sourceP768L28900S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0186.rowP768L28900S1O0 p w inside
  · subst k
    have same : P768L28900S2O0.box = b := Option.some.inj (sourceP768L28900S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0186.rowP768L28900S2O0 p w inside
  · subst k
    have same : P768L28900S5O0.box = b := Option.some.inj (sourceP768L28900S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0186.rowP768L28900S5O0 p w inside
  · subst k
    have same : P768L28900S10O0.box = b := Option.some.inj (sourceP768L28900S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0186.rowP768L28900S10O0 p w inside
  · subst k
    have same : P768L28900S11O0.box = b := Option.some.inj (sourceP768L28900S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0186.rowP768L28900S11O0 p w inside
  · subst k
    have same : P768L28900S16O0.box = b := Option.some.inj (sourceP768L28900S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0186.rowP768L28900S16O0 p w inside
  · subst k
    have same : P768L28900S17O0.box = b := Option.some.inj (sourceP768L28900S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0186.rowP768L28900S17O0 p w inside
  · subst k
    have same : P768L28904S0O0.box = b := Option.some.inj (sourceP768L28904S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0186.rowP768L28904S0O0 p w inside
  · subst k
    have same : P768L28904S1O0.box = b := Option.some.inj (sourceP768L28904S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0186.rowP768L28904S1O0 p w inside
  · subst k
    have same : P768L28904S6O0.box = b := Option.some.inj (sourceP768L28904S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0186.rowP768L28904S6O0 p w inside
  · subst k
    have same : P768L28904S7O0.box = b := Option.some.inj (sourceP768L28904S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0186.rowP768L28904S7O0 p w inside
  · subst k
    have same : P768L28904S12O0.box = b := Option.some.inj (sourceP768L28904S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0186.rowP768L28904S12O0 p w inside
  · subst k
    have same : P768L28904S13O0.box = b := Option.some.inj (sourceP768L28904S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0186.rowP768L28904S13O0 p w inside
  · subst k
    have same : P768L28906S2O0.box = b := Option.some.inj (sourceP768L28906S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0186.rowP768L28906S2O0 p w inside
  · subst k
    have same : P768L28906S5O0.box = b := Option.some.inj (sourceP768L28906S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0186.rowP768L28906S5O0 p w inside
  · subst k
    have same : P768L28906S6O0.box = b := Option.some.inj (sourceP768L28906S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0186.rowP768L28906S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0186
