import Cloud.Route.Crop.AppliedLinksPart0768Block0237
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0237
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,30632,16,0),P768L30632S16O0.box),((768,30632,18,0),P768L30632S18O0.box),((768,30632,19,0),P768L30632S19O0.box),((768,30633,6,0),P768L30633S6O0.box),((768,30633,11,0),P768L30633S11O0.box),((768,30635,0,0),P768L30635S0O0.box),((768,30635,2,0),P768L30635S2O0.box),((768,30635,6,0),P768L30635S6O0.box),((768,30635,7,0),P768L30635S7O0.box),((768,30635,9,0),P768L30635S9O0.box),((768,30635,15,0),P768L30635S15O0.box),((768,30635,16,0),P768L30635S16O0.box),((768,30635,17,0),P768L30635S17O0.box),((768,30640,29,0),P768L30640S29O0.box),((768,30827,0,0),P768L30827S0O0.box),((768,30869,0,0),P768L30869S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L30632S16O0 : source (768,30632,16,0) = some P768L30632S16O0.box := by decide +kernel
theorem sourceP768L30632S18O0 : source (768,30632,18,0) = some P768L30632S18O0.box := by decide +kernel
theorem sourceP768L30632S19O0 : source (768,30632,19,0) = some P768L30632S19O0.box := by decide +kernel
theorem sourceP768L30633S6O0 : source (768,30633,6,0) = some P768L30633S6O0.box := by decide +kernel
theorem sourceP768L30633S11O0 : source (768,30633,11,0) = some P768L30633S11O0.box := by decide +kernel
theorem sourceP768L30635S0O0 : source (768,30635,0,0) = some P768L30635S0O0.box := by decide +kernel
theorem sourceP768L30635S2O0 : source (768,30635,2,0) = some P768L30635S2O0.box := by decide +kernel
theorem sourceP768L30635S6O0 : source (768,30635,6,0) = some P768L30635S6O0.box := by decide +kernel
theorem sourceP768L30635S7O0 : source (768,30635,7,0) = some P768L30635S7O0.box := by decide +kernel
theorem sourceP768L30635S9O0 : source (768,30635,9,0) = some P768L30635S9O0.box := by decide +kernel
theorem sourceP768L30635S15O0 : source (768,30635,15,0) = some P768L30635S15O0.box := by decide +kernel
theorem sourceP768L30635S16O0 : source (768,30635,16,0) = some P768L30635S16O0.box := by decide +kernel
theorem sourceP768L30635S17O0 : source (768,30635,17,0) = some P768L30635S17O0.box := by decide +kernel
theorem sourceP768L30640S29O0 : source (768,30640,29,0) = some P768L30640S29O0.box := by decide +kernel
theorem sourceP768L30827S0O0 : source (768,30827,0,0) = some P768L30827S0O0.box := by decide +kernel
theorem sourceP768L30869S0O0 : source (768,30869,0,0) = some P768L30869S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,30632,16,0) ∨ k = (768,30632,18,0) ∨ k = (768,30632,19,0) ∨ k = (768,30633,6,0) ∨ k = (768,30633,11,0) ∨ k = (768,30635,0,0) ∨ k = (768,30635,2,0) ∨ k = (768,30635,6,0) ∨ k = (768,30635,7,0) ∨ k = (768,30635,9,0) ∨ k = (768,30635,15,0) ∨ k = (768,30635,16,0) ∨ k = (768,30635,17,0) ∨ k = (768,30640,29,0) ∨ k = (768,30827,0,0) ∨ k = (768,30869,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L30632S16O0.box = b := Option.some.inj (sourceP768L30632S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0237.rowP768L30632S16O0 p w inside
  · subst k
    have same : P768L30632S18O0.box = b := Option.some.inj (sourceP768L30632S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0237.rowP768L30632S18O0 p w inside
  · subst k
    have same : P768L30632S19O0.box = b := Option.some.inj (sourceP768L30632S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0237.rowP768L30632S19O0 p w inside
  · subst k
    have same : P768L30633S6O0.box = b := Option.some.inj (sourceP768L30633S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0237.rowP768L30633S6O0 p w inside
  · subst k
    have same : P768L30633S11O0.box = b := Option.some.inj (sourceP768L30633S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0237.rowP768L30633S11O0 p w inside
  · subst k
    have same : P768L30635S0O0.box = b := Option.some.inj (sourceP768L30635S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0237.rowP768L30635S0O0 p w inside
  · subst k
    have same : P768L30635S2O0.box = b := Option.some.inj (sourceP768L30635S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0237.rowP768L30635S2O0 p w inside
  · subst k
    have same : P768L30635S6O0.box = b := Option.some.inj (sourceP768L30635S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0237.rowP768L30635S6O0 p w inside
  · subst k
    have same : P768L30635S7O0.box = b := Option.some.inj (sourceP768L30635S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0237.rowP768L30635S7O0 p w inside
  · subst k
    have same : P768L30635S9O0.box = b := Option.some.inj (sourceP768L30635S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0237.rowP768L30635S9O0 p w inside
  · subst k
    have same : P768L30635S15O0.box = b := Option.some.inj (sourceP768L30635S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0237.rowP768L30635S15O0 p w inside
  · subst k
    have same : P768L30635S16O0.box = b := Option.some.inj (sourceP768L30635S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0237.rowP768L30635S16O0 p w inside
  · subst k
    have same : P768L30635S17O0.box = b := Option.some.inj (sourceP768L30635S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0237.rowP768L30635S17O0 p w inside
  · subst k
    have same : P768L30640S29O0.box = b := Option.some.inj (sourceP768L30640S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0237.rowP768L30640S29O0 p w inside
  · subst k
    have same : P768L30827S0O0.box = b := Option.some.inj (sourceP768L30827S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0237.rowP768L30827S0O0 p w inside
  · subst k
    have same : P768L30869S0O0.box = b := Option.some.inj (sourceP768L30869S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0237.rowP768L30869S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0237
